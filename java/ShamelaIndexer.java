package tool;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.lang.reflect.Constructor;
import java.lang.reflect.Method;
import java.nio.charset.Charset;
import java.nio.charset.CharsetEncoder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.ThreadFactory;
import java.util.concurrent.atomic.AtomicInteger;

import org.apache.lucene.analysis.Analyzer;
import org.apache.lucene.analysis.core.WhitespaceAnalyzer;
import org.apache.lucene.analysis.miscellaneous.PerFieldAnalyzerWrapper;
import org.apache.lucene.codecs.Codec;
import org.apache.lucene.document.Document;
import org.apache.lucene.document.FieldType;
import org.apache.lucene.index.CodecReader;
import org.apache.lucene.index.DirectoryReader;
import org.apache.lucene.index.DocValuesType;
import org.apache.lucene.index.FilterCodecReader;
import org.apache.lucene.index.IndexOptions;
import org.apache.lucene.index.IndexReader;
import org.apache.lucene.index.IndexWriter;
import org.apache.lucene.index.IndexWriterConfig;
import org.apache.lucene.index.LeafMetaData;
import org.apache.lucene.index.LeafReader;
import org.apache.lucene.index.LeafReaderContext;
import org.apache.lucene.index.PostingsEnum;
import org.apache.lucene.index.SegmentInfos;
import org.apache.lucene.index.SlowCodecReaderWrapper;
import org.apache.lucene.index.Term;
import org.apache.lucene.index.Terms;
import org.apache.lucene.index.TermsEnum;
import org.apache.lucene.index.TieredMergePolicy;
import org.apache.lucene.search.DocIdSetIterator;
import org.apache.lucene.search.IndexSearcher;
import org.apache.lucene.search.ScoreDoc;
import org.apache.lucene.search.Sort;
import org.apache.lucene.search.TermQuery;
import org.apache.lucene.search.TopDocs;
import org.apache.lucene.store.Directory;
import org.apache.lucene.store.FSDirectory;
import org.apache.lucene.util.Bits;
import org.apache.lucene.util.BytesRef;
import org.apache.lucene.util.FixedBitSet;
import org.apache.lucene.util.Version;

import ws.shamela.CustomAnalyzer;
import ws.shamela.CustomField;
import ws.shamela.MorphologyAnalyzer;
import ws.shamela.StemStore;

/**
 * ShamelaIndexer — جسر فهرسة صغير نقي الجافا لأداة الكتب والمصوَّرات للشاملة 4.
 *
 * يعمل عملية مستمرة ببروتوكول JSON-Lines عبر stdin/stdout بترميز UTF-8:
 * كل سطر طلب JSON يردّ عليه بسطر استجابة JSON واحد.
 * يستعمل مكتبات Lucene ومحللات الشاملة (ws.shamela) من مجلد الشاملة على جهاز
 * المستخدم وقت التشغيل عبر -cp؛ لا تُضمَّن أي مكتبة منها في هذا الجسر.
 *
 * الأوامر: ping, init, index_book, delete_book, commit, rollback,
 *          read_doc, read_aya, close
 *
 * مخزن الجذور: بايثون يقرأ جدول roots من database/service/S2.db ويمرر القاموس
 * في ملف JSON عند init؛ الجذور الجديدة التي يحسبها محلل الخليل تُجمع هنا
 * وتعود إلى بايثون في new_roots عند كل commit وclose ليحفظها في S2.db.
 *
 * يُترجم بـ javac --release 11 ليعمل مع جافا الشاملة 32-بت و64-بت معاً.
 */
public class ShamelaIndexer {

    // ------------------------------------------------------------------
    // JSON بسيط مكتوب يدوياً (بلا أي مكتبة خارجية)
    // ------------------------------------------------------------------
    static final class Json {
        private final char[] s;
        private int pos;

        private Json(String text) {
            this.s = text.toCharArray();
        }

        static Object parse(String text) {
            Json j = new Json(text);
            j.ws();
            Object v = j.value();
            j.ws();
            if (j.pos != j.s.length) {
                throw new IllegalArgumentException("JSON: trailing characters at " + j.pos);
            }
            return v;
        }

        private void ws() {
            while (pos < s.length && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) {
                pos++;
            }
        }

        private Object value() {
            if (pos >= s.length) {
                throw new IllegalArgumentException("JSON: unexpected end");
            }
            char c = s[pos];
            if (c == '{') {
                return object();
            }
            if (c == '[') {
                return array();
            }
            if (c == '"') {
                return string();
            }
            if (c == 't') {
                expect("true");
                return Boolean.TRUE;
            }
            if (c == 'f') {
                expect("false");
                return Boolean.FALSE;
            }
            if (c == 'n') {
                expect("null");
                return null;
            }
            return number();
        }

        private void expect(String lit) {
            if (pos + lit.length() > s.length || !lit.equals(new String(s, pos, lit.length()))) {
                throw new IllegalArgumentException("JSON: expected " + lit + " at " + pos);
            }
            pos += lit.length();
        }

        private Map<String, Object> object() {
            Map<String, Object> map = new LinkedHashMap<String, Object>();
            pos++; // {
            ws();
            if (pos < s.length && s[pos] == '}') {
                pos++;
                return map;
            }
            while (true) {
                ws();
                String key = string();
                ws();
                if (pos >= s.length || s[pos] != ':') {
                    throw new IllegalArgumentException("JSON: expected ':' at " + pos);
                }
                pos++;
                ws();
                map.put(key, value());
                ws();
                if (pos < s.length && s[pos] == ',') {
                    pos++;
                    continue;
                }
                if (pos < s.length && s[pos] == '}') {
                    pos++;
                    return map;
                }
                throw new IllegalArgumentException("JSON: expected ',' or '}' at " + pos);
            }
        }

        private List<Object> array() {
            List<Object> list = new ArrayList<Object>();
            pos++; // [
            ws();
            if (pos < s.length && s[pos] == ']') {
                pos++;
                return list;
            }
            while (true) {
                ws();
                list.add(value());
                ws();
                if (pos < s.length && s[pos] == ',') {
                    pos++;
                    continue;
                }
                if (pos < s.length && s[pos] == ']') {
                    pos++;
                    return list;
                }
                throw new IllegalArgumentException("JSON: expected ',' or ']' at " + pos);
            }
        }

        private String string() {
            if (pos >= s.length || s[pos] != '"') {
                throw new IllegalArgumentException("JSON: expected string at " + pos);
            }
            pos++;
            int start = pos;
            StringBuilder sb = null;
            while (pos < s.length) {
                char c = s[pos];
                if (c == '"') {
                    int end = pos++;
                    if (sb == null) {
                        return new String(s, start, end - start);
                    }
                    if (end > start) {
                        sb.append(s, start, end - start);
                    }
                    return sb.toString();
                }
                if (c == '\\') {
                    if (sb == null) {
                        sb = new StringBuilder(Math.max(32, pos - start + 32));
                    }
                    if (pos > start) {
                        sb.append(s, start, pos - start);
                    }
                    pos++;
                    if (pos >= s.length) {
                        break;
                    }
                    char e = s[pos++];
                    switch (e) {
                        case '"': sb.append('"'); break;
                        case '\\': sb.append('\\'); break;
                        case '/': sb.append('/'); break;
                        case 'b': sb.append('\b'); break;
                        case 'f': sb.append('\f'); break;
                        case 'n': sb.append('\n'); break;
                        case 'r': sb.append('\r'); break;
                        case 't': sb.append('\t'); break;
                        case 'u':
                            if (pos + 4 > s.length) {
                                throw new IllegalArgumentException("JSON: bad \\u escape");
                            }
                            sb.append((char) Integer.parseInt(new String(s, pos, 4), 16));
                            pos += 4;
                            break;
                        default:
                            throw new IllegalArgumentException("JSON: bad escape \\" + e);
                    }
                    start = pos;
                } else {
                    pos++;
                }
            }
            throw new IllegalArgumentException("JSON: unterminated string");
        }

        private Object number() {
            int start = pos;
            boolean floating = false;
            while (pos < s.length) {
                char c = s[pos];
                if (c >= '0' && c <= '9' || c == '-' || c == '+') {
                    pos++;
                } else if (c == '.' || c == 'e' || c == 'E') {
                    floating = true;
                    pos++;
                } else {
                    break;
                }
            }
            if (start == pos) {
                throw new IllegalArgumentException("JSON: bad value at " + pos);
            }
            String num = new String(s, start, pos - start);
            if (!floating) {
                try {
                    return Long.valueOf(num);
                } catch (NumberFormatException overflow) {
                    // يسقط إلى Double
                }
            }
            return Double.valueOf(num);
        }

        static String write(Object v) {
            StringBuilder sb = new StringBuilder();
            write(v, sb);
            return sb.toString();
        }

        @SuppressWarnings("unchecked")
        private static void write(Object v, StringBuilder sb) {
            if (v == null) {
                sb.append("null");
            } else if (v instanceof String) {
                writeString((String) v, sb);
            } else if (v instanceof Number || v instanceof Boolean) {
                sb.append(v.toString());
            } else if (v instanceof Map) {
                sb.append('{');
                boolean first = true;
                for (Map.Entry<String, Object> e : ((Map<String, Object>) v).entrySet()) {
                    if (!first) {
                        sb.append(',');
                    }
                    first = false;
                    writeString(e.getKey(), sb);
                    sb.append(':');
                    write(e.getValue(), sb);
                }
                sb.append('}');
            } else if (v instanceof Iterable) {
                sb.append('[');
                boolean first = true;
                for (Object item : (Iterable<Object>) v) {
                    if (!first) {
                        sb.append(',');
                    }
                    first = false;
                    write(item, sb);
                }
                sb.append(']');
            } else {
                writeString(String.valueOf(v), sb);
            }
        }

        private static void writeString(String str, StringBuilder sb) {
            sb.append('"');
            for (int i = 0; i < str.length(); i++) {
                char c = str.charAt(i);
                switch (c) {
                    case '"': sb.append("\\\""); break;
                    case '\\': sb.append("\\\\"); break;
                    case '\b': sb.append("\\b"); break;
                    case '\f': sb.append("\\f"); break;
                    case '\n': sb.append("\\n"); break;
                    case '\r': sb.append("\\r"); break;
                    case '\t': sb.append("\\t"); break;
                    default:
                        if (c < 0x20) {
                            sb.append(String.format("\\u%04x", (int) c));
                        } else {
                            sb.append(c);
                        }
                }
            }
            sb.append('"');
        }
    }

    // ------------------------------------------------------------------
    // مخزن الجذور في الذاكرة (نفس منطق SqliteStemStore في النسخة الأصلية)
    // ------------------------------------------------------------------
    static final class StemStoreImpl implements StemStore {
        // الحروف التي تبدأ بها الكلمات العربية القابلة للتجذير (حرفياً من الأصل)
        private static final String ARABIC =
                "\u0636\u0635\u062b\u0642\u0641\u063a\u0639\u0647\u062e\u062d\u062c\u0629"
                + "\u0634\u0633\u064a\u0649\u0628\u0644\u0627\u0622\u062a\u0646\u0645\u0643\u0648"
                + "\u0624\u0631\u0625\u0632\u0623\u062f\u0621\u0630\u0626\u0637\u0638";

        // القاموس الأولي من S2.db: token -> قائمة جذور، أو null إن كان معروفاً بلا جذور
        private static final List<String> NO_ROOT = Collections.emptyList();
        private volatile boolean skipAlkhalil = false;
        private final Map<String, List<String>> rootsDb;
        private final ConcurrentHashMap<String, List<String>> cache = new ConcurrentHashMap<String, List<String>>();
        // جذور جديدة محسوبة تنتظر أن يحفظها بايثون في S2.db: [token, "r1,r2" أو null]
        private final List<Object> newRoots = new ArrayList<Object>();
        private static final ThreadLocal<CharsetEncoder> CP1256 = new ThreadLocal<CharsetEncoder>() {
            @Override
            protected CharsetEncoder initialValue() {
                return Charset.forName("windows-1256").newEncoder();
            }
        };

        StemStoreImpl(Map<String, List<String>> rootsDb) {
            this.rootsDb = rootsDb;
        }

        void setSkipAlkhalil(boolean v) {
            this.skipAlkhalil = v;
        }

        public Set<String> findRoots(String token) {
            if (token == null || token.isEmpty()) {
                return singleton(token);
            }
            List<String> cached = cache.get(token);
            if (cached != null) {
                return cached == NO_ROOT ? singleton(token) : new HashSet<String>(cached);
            }
            if (ARABIC.indexOf(token.charAt(0)) < 0) {
                return singleton(token);
            }
            if (!CP1256.get().canEncode(token)) {
                return singleton(token);
            }
            if (!rootsDb.containsKey(token)) {
                return skipAlkhalil ? singleton(token) : null; // في الوضع السريع نكتفي بـ RootsFst وS2.db دون قفل الخليل
            }
            List<String> roots = rootsDb.get(token);
            cache.putIfAbsent(token, roots == null ? NO_ROOT : roots);
            return roots == null ? singleton(token) : new HashSet<String>(roots);
        }

        public void saveRoots(String token, Set<String> roots) {
            String joined = roots == null ? "" : String.join(",", roots);
            List<String> val = (!joined.isEmpty() && !joined.equals(token))
                    ? Arrays.asList(joined.split(",")) : NO_ROOT;
            if (cache.putIfAbsent(token, val) == null) {
                synchronized (newRoots) {
                    newRoots.add(Arrays.<Object>asList(token, val == NO_ROOT ? null : joined));
                }
            }
        }

        List<Object> drainNewRoots() {
            synchronized (newRoots) {
                List<Object> out = new ArrayList<Object>(newRoots);
                newRoots.clear();
                return out;
            }
        }

        private static Set<String> singleton(String token) {
            Set<String> set = new HashSet<String>();
            set.add(token);
            return set;
        }
    }

    // ------------------------------------------------------------------
    // الحقول والمحللات (مطابقة حرفية لنسخة JPype الأصلية)
    // ------------------------------------------------------------------
    private static final int ORD = 1, ID = 2, TEXT = 3, ANALYSE = 4, STORE = 5, KEY = 6;

    private Path home;
    private StemStoreImpl stemStore;
    private Analyzer wrapper;
    private final FieldType[] fieldTypes = new FieldType[7];
    private final Map<String, IndexWriter> writers = new HashMap<String, IndexWriter>();
    private final Map<String, DirectoryReader> readers = new HashMap<String, DirectoryReader>();
    private boolean initialized = false;

    private Codec codec;
    private String codecName;
    private boolean codecChecked = false;
    private final int indexThreads = Math.max(1, Math.min(8, Runtime.getRuntime().availableProcessors()));
    private ExecutorService indexPool;

    ShamelaIndexer() {
        initFieldTypes();
    }

    private void initFieldTypes() {
        for (int ftype = ORD; ftype <= KEY; ftype++) {
            FieldType lft = new FieldType();
            lft.setStoreTermVectorOffsets(false);
            lft.setStoreTermVectorPayloads(false);
            lft.setStoreTermVectorPositions(false);
            lft.setStoreTermVectors(false);
            lft.setOmitNorms(true);
            lft.setStored(ftype == ID || ftype == TEXT || ftype == STORE);
            lft.setDocValuesType(ftype == ORD ? DocValuesType.NUMERIC : DocValuesType.NONE);
            if (ftype == TEXT || ftype == ANALYSE) {
                lft.setTokenized(true);
                lft.setIndexOptions(IndexOptions.DOCS_AND_FREQS_AND_POSITIONS);
            } else {
                lft.setTokenized(false);
                lft.setIndexOptions(ftype == STORE || ftype == ORD
                        ? IndexOptions.NONE : IndexOptions.DOCS);
            }
            lft.freeze();
            fieldTypes[ftype] = lft;
        }
    }

    private static String digitsOnly(String text) {
        if (text == null || text.isEmpty()) {
            return "";
        }
        StringBuilder sb = null;
        boolean needSpace = false;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (Character.isDigit(c)) {
                if (sb == null) {
                    sb = new StringBuilder(32);
                } else if (needSpace) {
                    sb.append(' ');
                }
                sb.append(c);
                needSpace = false;
            } else if (sb != null) {
                needSpace = true;
            }
        }
        return sb == null ? "" : sb.toString();
    }

    private synchronized ExecutorService ensurePool() {
        if (indexPool == null || indexPool.isShutdown()) {
            final AtomicInteger seq = new AtomicInteger(1);
            indexPool = Executors.newFixedThreadPool(indexThreads, new ThreadFactory() {
                @Override
                public Thread newThread(Runnable r) {
                    Thread t = new Thread(r, "shamela-idx-" + seq.getAndIncrement());
                    t.setDaemon(true);
                    return t;
                }
            });
        }
        return indexPool;
    }

    private synchronized void shutdownPool() {
        if (indexPool != null) {
            indexPool.shutdownNow();
            indexPool = null;
        }
    }

    private static void put(Map<String, String> m, String k, String v) {
        m.put(k, v);
    }

    private static Map<String, String> basicMap() {
        Map<String, String> m = new HashMap<String, String>();
            put(m, "\u0640", "");
            put(m, "\ufdfa", "");
            put(m, "\ufdfb", "");
            put(m, "\ufd40", "");
            put(m, "\ufd4f", "");
            put(m, "\ufdff", "");
            put(m, "\ufd4a", "");
            put(m, "\ufd44", "");
            put(m, "\ufd43", "");
            put(m, "\ufd45", "");
            put(m, "\ufd42", "");
            put(m, "\ufd41", "");
            put(m, "\ufdfe", "");
            put(m, "\ufd4e", "");
            put(m, "\ufd47", "");
            put(m, "\ufd4d", "");
            put(m, "\ufd48", "");
            put(m, "\ufd49", "");
            put(m, "\ufd4c", "");
            put(m, "\ufdfd", "");
            put(m, "\ufd4b", "");
            put(m, "\ufdcf", "");
            put(m, "\ufd46", "");
            put(m, "\u06af", "\u0643");
            put(m, "\u067e", "\u0628");
            put(m, "\u0686", "\u062c");
        return m;
    }

    private static List<Map<String, String>> shamelaCharMaps() {
        List<Map<String, String>> maps = new ArrayList<Map<String, String>>();
        maps.add(basicMap());
        Map<String, String> m;
        m = new HashMap<String, String>();
            put(m, "\u064e", "");
            put(m, "\u064b", "");
            put(m, "\u064f", "");
            put(m, "\u064c", "");
            put(m, "\u0650", "");
            put(m, "\u064d", "");
            put(m, "\u0652", "");
            put(m, "\u0651", "");
        maps.add(m);
        m = new HashMap<String, String>();
            put(m, "\u0671", "\u0627");
            put(m, "\u0622", "\u0627");
            put(m, "\u0623", "\u0627");
            put(m, "\u0625", "\u0627");
            put(m, "\u0649", "\u064a");
            put(m, "\u0624", "\u0648");
            put(m, "\u0629", "\u0647");
        maps.add(m);
        m = new HashMap<String, String>();
            put(m, "\u0621\u0627", "\u0621");
            put(m, "\u064a\u0621", "\u0626");
        maps.add(m);
        m = new HashMap<String, String>();
            put(m, "\u0626\u0648", "\u0648\u0648");
            put(m, "\u0621\u0648", "\u0648\u0648");
            put(m, "\u0631\u062d\u0645\u0627\u0646", "\u0631\u062d\u0645\u0646");
            put(m, "\u0633\u0645\u0627\u0648\u0627\u062a", "\u0633\u0645\u0648\u0627\u062a");
            put(m, "\u0645\u0627\u0626\u0647", "\u0645\u0626\u0647");
            put(m, "\u0645\u0627\u0626\u062a", "\u0645\u0626\u062a");
            put(m, "\u0633\u0645\u0627\u0639\u064a\u0644", "\u0633\u0645\u0639\u064a\u0644");
            put(m, "\u0628\u0631\u0627\u0647\u0627\u0645", "\u0628\u0631\u0627\u0647\u064a\u0645");
            put(m, "\u0627\u0633\u062d\u0627\u0642", "\u0627\u0633\u062d\u0642");
            put(m, "\u0647\u0627\u0630\u0627", "\u0647\u0630\u0627");
            put(m, "\u0647\u0627\u0630\u064a\u0646", "\u0647\u0630\u064a\u0646");
            put(m, "\u0647\u0627\u0624\u0644\u0627\u0621", "\u0647\u0624\u0644\u0627\u0621");
            put(m, "\u0627\u0648\u0644\u0627\u0626\u0643", "\u0627\u0648\u0644\u0626\u0643");
        maps.add(m);
        m = new HashMap<String, String>();
            put(m, "\u0626", "\u064a");
            put(m, "\u062f\u0627\u0648\u0648\u062f", "\u062f\u0627\u0648\u062f");
            put(m, "\u0637\u0627\u0648\u0648\u0633", "\u0637\u0627\u0648\u0633");
        maps.add(m);
        m = new HashMap<String, String>();
            put(m, "\u0633\u0641\u0631\u0627\u064a\u064a\u0646", "\u0633\u0641\u0631\u0627\u064a\u0646");
        maps.add(m);
        return maps;
    }

    @SuppressWarnings({"unchecked", "rawtypes"})
    private static LinkedHashSet jlset(List<Map<String, String>> maps) {
        LinkedHashSet set = new LinkedHashSet();
        for (Map<String, String> m : maps) {
            set.add(new HashMap<String, String>(m));
        }
        return set;
    }

    @SuppressWarnings({"unchecked", "rawtypes"})
    private Analyzer analyzers() {
        if (wrapper == null) {
            Map<String, String> ibn = new HashMap<String, String>();
            ibn.put("\u0627\u0628\u0646", "\u0628\u0646"); // ابن -> بن
            Analyzer shamela = new CustomAnalyzer(
                    "letter", jlset(shamelaCharMaps()), jlset(Collections.singletonList(ibn)));
            Analyzer stem = new MorphologyAnalyzer(
                    jlset(Collections.singletonList(basicMap())), stemStore, Boolean.TRUE);
            Analyzer white = new WhitespaceAnalyzer();
            Map<String, Analyzer> perField = new HashMap<String, Analyzer>();
            for (String f : new String[]{"body", "foot", "comment", "hint", "single", "double", "author"}) {
                perField.put(f, shamela);
            }
            for (String f : new String[]{"m_body", "m_foot", "m_comment", "m_hint"}) {
                perField.put(f, stem);
            }
            for (String f : new String[]{"n_body", "n_foot", "n_comment", "n_hint", "esnad"}) {
                perField.put(f, white);
            }
            wrapper = new PerFieldAnalyzerWrapper(white, perField);
        }
        return wrapper;
    }

    private CustomField field(String name, int ftype, Object value) {
        FieldType lft = fieldTypes[ftype];
        if (ftype == ORD) {
            return new CustomField(name, ((Number) value).intValue(), lft);
        }
        return new CustomField(name, String.valueOf(value), lft);
    }

    // Codec بأحدث صيغة متاحة في مكتبات الشاملة (Lucene 9 و10 معاً)
    private Codec codec() {
        if (codecChecked) {
            return codec;
        }
        codecChecked = true;
        String[] names = {
            "org.apache.lucene.codecs.lucene104.Lucene104Codec",
            "org.apache.lucene.codecs.lucene103.Lucene103Codec",
            "org.apache.lucene.codecs.lucene912.Lucene912Codec",
            "org.apache.lucene.codecs.lucene99.Lucene99Codec",
            "org.apache.lucene.codecs.lucene95.Lucene95Codec",
        };
        for (String name : names) {
            try {
                Class<?> cls = Class.forName(name);
                Object instance = null;
                try {
                    Class<?> modeCls = Class.forName(name + "$Mode");
                    @SuppressWarnings({"unchecked", "rawtypes"})
                    Object best = Enum.valueOf((Class<Enum>) modeCls, "BEST_SPEED");
                    Constructor<?> cons = cls.getConstructor(modeCls);
                    instance = cons.newInstance(best);
                } catch (Exception noMode) {
                    instance = cls.getConstructor().newInstance();
                }
                codec = (Codec) instance;
                codecName = name.substring(name.lastIndexOf('.') + 1);
                return codec;
            } catch (Throwable notPresent) {
                // جرّب التالي؛ وإن لم يوجد أي منها بقي الافتراضي
            }
        }
        return null;
    }

    private static String luceneVersion() {
        try {
            Class<?> v = Class.forName("org.apache.lucene.util.Version");
            Object latest = v.getField("LATEST").get(null);
            return String.valueOf(latest);
        } catch (Throwable e) {
            return "unknown";
        }
    }

    private IndexWriter writer(String indexName) throws IOException {
        IndexWriter w = writers.get(indexName);
        if (w == null) {
            IndexWriterConfig config = new IndexWriterConfig(analyzers());
            boolean is64 = System.getProperty("os.arch", "").contains("64");
            if ("page".equals(indexName)) {
                config.setRAMBufferSizeMB(is64 ? 192.0 : 64.0);
            } else if ("title".equals(indexName)) {
                config.setRAMBufferSizeMB(32.0);
            } else {
                config.setRAMBufferSizeMB(16.0);
            }
            TieredMergePolicy mp = new TieredMergePolicy();
            mp.setMaxMergeAtOnce(20);
            mp.setSegmentsPerTier(20.0);
            mp.setFloorSegmentMB(8.0);
            config.setMergePolicy(mp);
            Codec c = codec();
            if (c != null) {
                config.setCodec(c);
            }
            Path path = home.resolve("database").resolve("store").resolve(indexName);
            Files.createDirectories(path);
            w = new IndexWriter(FSDirectory.open(path), config);
            writers.put(indexName, w);
        }
        return w;
    }

    private void closeWriters() {
        for (IndexWriter w : writers.values()) {
            try {
                w.close();
            } catch (Exception ignored) {
            }
        }
        writers.clear();
    }

    private void closeReaders() {
        for (DirectoryReader r : readers.values()) {
            try {
                r.close();
            } catch (Exception ignored) {
            }
        }
        readers.clear();
    }

    // ------------------------------------------------------------------
    // بناء الوثائق (مطابقة لـ _base_doc و_index_pages و_index_book و_index_author)
    // ------------------------------------------------------------------
    private Document baseDoc(long bookId, long bookDate, long authorId, String docId, long pageValue) {
        Document doc = new Document();
        doc.add(field("id", ID, docId));
        doc.add(field("book_key", KEY, String.valueOf(bookId)));
        doc.add(field("date", ORD, bookDate));
        doc.add(field("author", ORD, authorId));
        doc.add(field("book", ORD, bookId));
        doc.add(field("page", ORD, pageValue));
        return doc;
    }

    private void indexPageItem(IndexWriter writer, long bookId, long bookDate, long authorId,
                               boolean isNew, Map<String, Object> page) throws IOException {
        long i = asLong(page.get("i"));
        String docId = bookId + "-" + i;
        Document doc = baseDoc(bookId, bookDate, authorId, docId, i);
        for (String name : new String[]{"body", "foot"}) {
            String value = asString(page.get(name));
            if (value != null && !value.isEmpty()) {
                doc.add(field(name, TEXT, value));
                doc.add(field("m_" + name, ANALYSE, value));
                Object nObj = page.get("n_" + name);
                String nValue = nObj != null ? String.valueOf(nObj) : digitsOnly(value);
                if (!nValue.isEmpty()) {
                    doc.add(field("n_" + name, ANALYSE, nValue));
                }
            }
        }
        if (isNew) {
            writer.addDocument(doc);
        } else {
            writer.updateDocument(new Term("id", docId), doc);
        }
    }

    private void indexTitleItem(IndexWriter writer, long bookId, long bookDate, long authorId,
                                boolean isNew, Map<String, Object> title) throws IOException {
        long i = asLong(title.get("i"));
        String docId = bookId + "-" + i;
        String text = asString(title.get("text"));
        Document doc = baseDoc(bookId, bookDate, authorId, docId, i);
        doc.add(field("body", TEXT, text));
        doc.add(field("m_body", ANALYSE, text));
        Object nObj = title.get("n_body");
        String nValue = nObj != null ? String.valueOf(nObj) : digitsOnly(text);
        if (!nValue.isEmpty()) {
            doc.add(field("n_body", ANALYSE, nValue));
        }
        doc.add(field("parent", KEY, String.valueOf(asLong(title.get("parent")))));
        if (isNew) {
            writer.addDocument(doc);
        } else {
            writer.updateDocument(new Term("id", docId), doc);
        }
    }

    private static void awaitFutures(List<Future<?>> futures) throws IOException {
        IOException firstIo = null;
        RuntimeException firstRt = null;
        for (Future<?> f : futures) {
            try {
                f.get();
            } catch (InterruptedException ie) {
                Thread.currentThread().interrupt();
                if (firstRt == null) {
                    firstRt = new RuntimeException("Indexing interrupted", ie);
                }
            } catch (ExecutionException ee) {
                Throwable cause = ee.getCause();
                if (cause instanceof IOException) {
                    if (firstIo == null) firstIo = (IOException) cause;
                } else if (cause instanceof RuntimeException) {
                    if (firstRt == null) firstRt = (RuntimeException) cause;
                } else if (firstRt == null) {
                    firstRt = new RuntimeException(cause);
                }
            }
        }
        if (firstIo != null) throw firstIo;
        if (firstRt != null) throw firstRt;
    }

    private void indexBook(Map<String, Object> req) throws IOException {
        Long bookId = asLong(req.get("book_id"));
        Long bookDate = asLong(req.get("book_date"));
        Long authorId = asLong(req.get("author_id"));
        boolean isNew = Boolean.TRUE.equals(req.get("is_new"));

        final List<Object> pages = asList(req.get("pages"));
        if (!pages.isEmpty()) {
            final IndexWriter writer = writer("page");
            final long bId = bookId, bDate = bookDate, aId = authorId;
            if (isNew && indexThreads > 1 && pages.size() >= 16) {
                ExecutorService pool = ensurePool();
                int n = pages.size();
                int slice = (n + indexThreads - 1) / indexThreads;
                List<Future<?>> futures = new ArrayList<Future<?>>(indexThreads);
                for (int s = 0; s < n; s += slice) {
                    final int from = s;
                    final int to = Math.min(n, s + slice);
                    futures.add(pool.submit(new Runnable() {
                        @Override
                        public void run() {
                            try {
                                for (int k = from; k < to; k++) {
                                    indexPageItem(writer, bId, bDate, aId, true, asMap(pages.get(k)));
                                }
                            } catch (IOException e) {
                                throw new RuntimeException(e);
                            }
                        }
                    }));
                }
                awaitFutures(futures);
            } else {
                for (Object item : pages) {
                    indexPageItem(writer, bId, bDate, aId, isNew, asMap(item));
                }
            }
        }

        final List<Object> titles = asList(req.get("titles"));
        if (!titles.isEmpty()) {
            final IndexWriter writer = writer("title");
            final long bId = bookId, bDate = bookDate, aId = authorId;
            if (isNew && indexThreads > 1 && titles.size() >= 32) {
                ExecutorService pool = ensurePool();
                int n = titles.size();
                int slice = (n + indexThreads - 1) / indexThreads;
                List<Future<?>> futures = new ArrayList<Future<?>>(indexThreads);
                for (int s = 0; s < n; s += slice) {
                    final int from = s;
                    final int to = Math.min(n, s + slice);
                    futures.add(pool.submit(new Runnable() {
                        @Override
                        public void run() {
                            try {
                                for (int k = from; k < to; k++) {
                                    indexTitleItem(writer, bId, bDate, aId, true, asMap(titles.get(k)));
                                }
                            } catch (IOException e) {
                                throw new RuntimeException(e);
                            }
                        }
                    }));
                }
                awaitFutures(futures);
            } else {
                for (Object item : titles) {
                    indexTitleItem(writer, bId, bDate, aId, isNew, asMap(item));
                }
            }
        }

        if (Boolean.TRUE.equals(req.get("book_doc"))) {
            String sId = String.valueOf(bookId);
            String bookName = asString(req.get("book_name"));
            String authorName = asString(req.get("author_name"));
            String biblio = asString(req.get("bibliography"));
            Document shortDoc = new Document();
            shortDoc.add(field("id", ID, sId));
            shortDoc.add(field("single", ANALYSE, bookName));
            shortDoc.add(field("double", ANALYSE, bookName + " " + authorName));
            writer("s_book").updateDocument(new Term("id", sId), shortDoc);

            Document doc = new Document();
            doc.add(field("id", ID, sId));
            doc.add(field("date", ORD, bookDate));
            doc.add(field("author", ORD, authorId));
            doc.add(field("book", ORD, bookId));
            String analyzed = bookName + " " + authorName + " " + biblio;
            doc.add(field("body", ANALYSE, analyzed));
            doc.add(field("m_body", ANALYSE, analyzed));
            doc.add(field("body_store", STORE, biblio));
            String nValue = asString(req.get("bibliography_digits"));
            if (nValue != null && !nValue.isEmpty()) {
                doc.add(field("n_body", ANALYSE, nValue));
            }
            writer("book").updateDocument(new Term("id", sId), doc);
        }

        Map<String, Object> newAuthor = asMap(req.get("new_author"));
        if (newAuthor != null) {
            long aid = asLong(newAuthor.get("author_id"));
            String sId = String.valueOf(aid);
            String name = asString(newAuthor.get("name"));
            String bio = asString(newAuthor.get("bio"));
            Document shortDoc = new Document();
            shortDoc.add(field("id", ID, sId));
            shortDoc.add(field("author", ANALYSE, name));
            writer("s_author").updateDocument(new Term("id", sId), shortDoc);

            Document doc = new Document();
            String analyzed = bio != null && !bio.isEmpty() ? name + " " + bio : name;
            doc.add(field("id", ID, sId));
            doc.add(field("date", ORD, asLong(newAuthor.get("death"))));
            doc.add(field("author_id", ORD, aid));
            doc.add(field("body", ANALYSE, analyzed));
            doc.add(field("m_body", ANALYSE, analyzed));
            if (bio != null && !bio.isEmpty()) {
                doc.add(field("body_store", STORE, bio));
                String nValue = asString(newAuthor.get("bio_digits"));
                if (nValue != null && !nValue.isEmpty()) {
                    doc.add(field("n_body", ANALYSE, nValue));
                }
            }
            writer("author").updateDocument(new Term("id", sId), doc);
        }
    }

    private Map<String, Object> cloneBook(Map<String, Object> req) throws Exception {
        long srcBookId = asLong(req.get("src_book_id"));
        long dstBookId = asLong(req.get("dst_book_id"));
        long bookDate = asLong(req.get("book_date"));
        long authorId = asLong(req.get("author_id"));
        String bookName = asString(req.get("book_name"));
        String authorName = asString(req.get("author_name"));
        if (authorName == null) authorName = "";
        Map<String, Object> titleParents = asMap(req.get("title_parents"));
        String srcKey = String.valueOf(srcBookId);

        // 1. Read all stored pages of srcBookId from store/page (read-only reader)
        List<Map<String, Object>> pageItems = new ArrayList<Map<String, Object>>();
        Path pageDir = home.resolve("database").resolve("store").resolve("page");
        if (Files.isDirectory(pageDir)) {
            DirectoryReader r = DirectoryReader.open(FSDirectory.open(pageDir));
            try {
                IndexSearcher searcher = new IndexSearcher(r);
                TopDocs hits = searcher.search(new TermQuery(new Term("book_key", srcKey)), Math.min(Math.max(1, r.maxDoc()), 500000));
                for (ScoreDoc sd : hits.scoreDocs) {
                    Document doc = storedDocument(r, sd.doc);
                    String id = doc.get("id");
                    if (id == null) continue;
                    int dash = id.lastIndexOf('-');
                    if (dash < 0) continue;
                    long i = Long.parseLong(id.substring(dash + 1).trim());
                    String body = doc.get("body");
                    String foot = doc.get("foot");
                    if ((body != null && !body.isEmpty()) || (foot != null && !foot.isEmpty())) {
                        Map<String, Object> item = new HashMap<String, Object>(4);
                        item.put("i", Long.valueOf(i));
                        if (body != null && !body.isEmpty()) item.put("body", body);
                        if (foot != null && !foot.isEmpty()) item.put("foot", foot);
                        pageItems.add(item);
                    }
                }
            } finally {
                r.close();
            }
        }
        if (!pageItems.isEmpty()) {
            final IndexWriter pw = writer("page");
            if (indexThreads > 1 && pageItems.size() >= 16) {
                ExecutorService pool = ensurePool();
                int n = pageItems.size();
                int slice = (n + indexThreads - 1) / indexThreads;
                List<Future<?>> futures = new ArrayList<Future<?>>(indexThreads);
                for (int s = 0; s < n; s += slice) {
                    final int from = s;
                    final int to = Math.min(n, s + slice);
                    futures.add(pool.submit(new Runnable() {
                        @Override
                        public void run() {
                            try {
                                for (int k = from; k < to; k++) {
                                    indexPageItem(pw, dstBookId, bookDate, authorId, true, pageItems.get(k));
                                }
                            } catch (IOException e) {
                                throw new RuntimeException(e);
                            }
                        }
                    }));
                }
                awaitFutures(futures);
            } else {
                for (Map<String, Object> item : pageItems) {
                    indexPageItem(pw, dstBookId, bookDate, authorId, true, item);
                }
            }
        }

        // 2. Read all stored titles of srcBookId from store/title (read-only reader)
        List<Map<String, Object>> titleItems = new ArrayList<Map<String, Object>>();
        Path titleDir = home.resolve("database").resolve("store").resolve("title");
        if (Files.isDirectory(titleDir)) {
            DirectoryReader r = DirectoryReader.open(FSDirectory.open(titleDir));
            try {
                IndexSearcher searcher = new IndexSearcher(r);
                TopDocs hits = searcher.search(new TermQuery(new Term("book_key", srcKey)), Math.min(Math.max(1, r.maxDoc()), 500000));
                for (ScoreDoc sd : hits.scoreDocs) {
                    Document doc = storedDocument(r, sd.doc);
                    String id = doc.get("id");
                    if (id == null) continue;
                    int dash = id.lastIndexOf('-');
                    if (dash < 0) continue;
                    long i = Long.parseLong(id.substring(dash + 1).trim());
                    String text = doc.get("body");
                    if (text == null) text = "";
                    long parent = 0L;
                    if (titleParents != null) {
                        Object pObj = titleParents.get(String.valueOf(i));
                        if (pObj != null) parent = asLong(pObj);
                    }
                    Map<String, Object> item = new HashMap<String, Object>(4);
                    item.put("i", Long.valueOf(i));
                    item.put("text", text);
                    item.put("parent", Long.valueOf(parent));
                    titleItems.add(item);
                }
            } finally {
                r.close();
            }
        }
        if (!titleItems.isEmpty()) {
            final IndexWriter tw = writer("title");
            if (indexThreads > 1 && titleItems.size() >= 32) {
                ExecutorService pool = ensurePool();
                int n = titleItems.size();
                int slice = (n + indexThreads - 1) / indexThreads;
                List<Future<?>> futures = new ArrayList<Future<?>>(indexThreads);
                for (int s = 0; s < n; s += slice) {
                    final int from = s;
                    final int to = Math.min(n, s + slice);
                    futures.add(pool.submit(new Runnable() {
                        @Override
                        public void run() {
                            try {
                                for (int k = from; k < to; k++) {
                                    indexTitleItem(tw, dstBookId, bookDate, authorId, true, titleItems.get(k));
                                }
                            } catch (IOException e) {
                                throw new RuntimeException(e);
                            }
                        }
                    }));
                }
                awaitFutures(futures);
            } else {
                for (Map<String, Object> item : titleItems) {
                    indexTitleItem(tw, dstBookId, bookDate, authorId, true, item);
                }
            }
        }

        // 3. Read bibliography from store/book and index new s_book + book docs for dstBookId
        String biblio = null;
        Path bookDir = home.resolve("database").resolve("store").resolve("book");
        if (Files.isDirectory(bookDir)) {
            DirectoryReader r = DirectoryReader.open(FSDirectory.open(bookDir));
            try {
                IndexSearcher searcher = new IndexSearcher(r);
                TopDocs hits = searcher.search(new TermQuery(new Term("id", srcKey)), 1);
                if (hits.scoreDocs.length > 0) {
                    Document doc = storedDocument(r, hits.scoreDocs[0].doc);
                    biblio = doc.get("body_store");
                }
            } finally {
                r.close();
            }
        }
        if (biblio == null || biblio.isEmpty()) {
            biblio = "الكتاب: " + bookName + "\rالمؤلف: " + authorName;
        }
        String sId = String.valueOf(dstBookId);
        Document shortDoc = new Document();
        shortDoc.add(field("id", ID, sId));
        shortDoc.add(field("single", ANALYSE, bookName));
        shortDoc.add(field("double", ANALYSE, bookName + " " + authorName));
        writer("s_book").updateDocument(new Term("id", sId), shortDoc);

        Document bDoc = new Document();
        bDoc.add(field("id", ID, sId));
        bDoc.add(field("date", ORD, bookDate));
        bDoc.add(field("author", ORD, authorId));
        bDoc.add(field("book", ORD, dstBookId));
        String analyzed = bookName + " " + authorName + " " + biblio;
        bDoc.add(field("body", ANALYSE, analyzed));
        bDoc.add(field("m_body", ANALYSE, analyzed));
        bDoc.add(field("body_store", STORE, biblio));
        String nValue = digitsOnly(biblio);
        if (nValue != null && !nValue.isEmpty()) {
            bDoc.add(field("n_body", ANALYSE, nValue));
        }
        writer("book").updateDocument(new Term("id", sId), bDoc);

        Map<String, Object> out = new LinkedHashMap<String, Object>();
        out.put("pages", Integer.valueOf(pageItems.size()));
        out.put("titles", Integer.valueOf(titleItems.size()));
        return out;
    }

    private static int readIndexMajor(Path indexPath) {
        if (indexPath != null && Files.isDirectory(indexPath)) {
            try {
                Directory d = FSDirectory.open(indexPath);
                try {
                    if (DirectoryReader.indexExists(d)) {
                        int m = SegmentInfos.readLatestCommit(d).getIndexCreatedVersionMajor();
                        if (m >= Version.MIN_SUPPORTED_MAJOR && m <= Version.LATEST.major) {
                            return m;
                        }
                    }
                } finally {
                    d.close();
                }
            } catch (Throwable ignored) {
            }
        }
        return Version.LATEST.major;
    }

    private static LeafMetaData metaDataWithMajor(LeafMetaData orig, int targetMajor) {
        try {
            Object origObj = orig;
            Version latest = Version.LATEST;
            int major = targetMajor;
            if (major < Version.MIN_SUPPORTED_MAJOR) {
                major = Version.MIN_SUPPORTED_MAJOR;
            } else if (major > latest.major) {
                major = latest.major;
            }
            Sort sort = null;
            if (origObj != null) {
                try {
                    sort = (Sort) origObj.getClass().getMethod("sort").invoke(origObj);
                } catch (Throwable ignored) {
                    try {
                        sort = (Sort) origObj.getClass().getMethod("getSort").invoke(origObj);
                    } catch (Throwable ignored2) {
                    }
                }
            }
            boolean hasBlocks = false;
            if (origObj != null) {
                try {
                    Object hb = origObj.getClass().getMethod("hasBlocks").invoke(origObj);
                    hasBlocks = Boolean.TRUE.equals(hb);
                } catch (Throwable ignored) {
                }
            }
            try {
                Constructor<LeafMetaData> c4 = LeafMetaData.class.getConstructor(
                        int.class, Version.class, Sort.class, boolean.class);
                return c4.newInstance(Integer.valueOf(major), latest, sort, Boolean.valueOf(hasBlocks));
            } catch (NoSuchMethodException no4) {
                Constructor<LeafMetaData> c3 = LeafMetaData.class.getConstructor(
                        int.class, Version.class, Sort.class);
                return c3.newInstance(Integer.valueOf(major), latest, sort);
            }
        } catch (Throwable e) {
            return orig;
        }
    }

    private long exportOneStore(String storeName, String keyField, List<String> idStrings, Path outStoreRoot) throws IOException {
        if (idStrings == null || idStrings.isEmpty()) {
            return 0L;
        }
        Path srcDir = home.resolve("database").resolve("store").resolve(storeName);
        if (!Files.isDirectory(srcDir)) {
            return 0L;
        }
        Directory dir = FSDirectory.open(srcDir);
        try {
            if (!DirectoryReader.indexExists(dir)) {
                return 0L;
            }
            int rawSrcMajor = Version.LATEST.major;
            try {
                int m = SegmentInfos.readLatestCommit(dir).getIndexCreatedVersionMajor();
                if (m >= Version.MIN_SUPPORTED_MAJOR && m <= Version.LATEST.major) {
                    rawSrcMajor = m;
                }
            } catch (Throwable ignored) {
            }
            final int srcMajor = rawSrcMajor;
            DirectoryReader reader = DirectoryReader.open(dir);
            try {
                List<CodecReader> slices = new ArrayList<CodecReader>();
                long totalKept = 0L;
                for (LeafReaderContext ctx : reader.leaves()) {
                    LeafReader leaf = ctx.reader();
                    int maxDoc = leaf.maxDoc();
                    if (maxDoc <= 0) {
                        continue;
                    }
                    Terms terms = leaf.terms(keyField);
                    if (terms == null) {
                        continue;
                    }
                    TermsEnum te = terms.iterator();
                    Bits origLive = leaf.getLiveDocs();
                    FixedBitSet liveSet = new FixedBitSet(maxDoc);
                    PostingsEnum postings = null;
                    for (String idStr : idStrings) {
                        if (te.seekExact(new BytesRef(idStr))) {
                            postings = te.postings(postings, PostingsEnum.NONE);
                            int doc;
                            while ((doc = postings.nextDoc()) != DocIdSetIterator.NO_MORE_DOCS) {
                                if (origLive == null || origLive.get(doc)) {
                                    liveSet.set(doc);
                                }
                            }
                        }
                    }
                    final int kept = liveSet.cardinality();
                    if (kept == 0) {
                        continue;
                    }
                    totalKept += kept;
                    final CodecReader cr = (leaf instanceof CodecReader)
                            ? (CodecReader) leaf
                            : SlowCodecReaderWrapper.wrap(leaf);
                    slices.add(new FilterCodecReader(cr) {
                        @Override
                        public Bits getLiveDocs() {
                            return liveSet;
                        }

                        @Override
                        public int numDocs() {
                            return kept;
                        }

                        @Override
                        public LeafMetaData getMetaData() {
                            return metaDataWithMajor(cr.getMetaData(), srcMajor);
                        }

                        @Override
                        public IndexReader.CacheHelper getCoreCacheHelper() {
                            return null;
                        }

                        @Override
                        public IndexReader.CacheHelper getReaderCacheHelper() {
                            return null;
                        }
                    });
                }
                if (totalKept == 0L || slices.isEmpty()) {
                    return 0L;
                }
                Path dstDir = outStoreRoot.resolve(storeName);
                Files.createDirectories(dstDir);
                IndexWriterConfig cfg = new IndexWriterConfig(analyzers());
                cfg.setIndexCreatedVersionMajor(srcMajor);
                cfg.setRAMBufferSizeMB(64.0);
                TieredMergePolicy mp = new TieredMergePolicy();
                mp.setMaxMergeAtOnce(20);
                mp.setSegmentsPerTier(20.0);
                mp.setFloorSegmentMB(8.0);
                cfg.setMergePolicy(mp);
                Codec c = codec();
                if (c != null) {
                    cfg.setCodec(c);
                }
                Directory dstFs = FSDirectory.open(dstDir);
                try (IndexWriter outWriter = new IndexWriter(dstFs, cfg)) {
                    outWriter.addIndexes(slices.toArray(new CodecReader[0]));
                    outWriter.commit();
                } finally {
                    dstFs.close();
                }
                return totalKept;
            } finally {
                reader.close();
            }
        } finally {
            dir.close();
        }
    }

    private List<String> toIdStrings(List<Object> raw) {
        if (raw == null || raw.isEmpty()) {
            return Collections.emptyList();
        }
        LinkedHashSet<String> set = new LinkedHashSet<String>(raw.size());
        for (Object item : raw) {
            if (item != null) {
                set.add(String.valueOf(asLong(item)));
            }
        }
        return new ArrayList<String>(set);
    }

    private long updateOneStore(String storeName, String keyField,
                                List<String> deleteIds, List<String> exportIds,
                                Path vaultStoreRoot) throws IOException {
        Path dstDir = vaultStoreRoot.resolve(storeName);
        boolean hasDeletes = deleteIds != null && !deleteIds.isEmpty();
        boolean hasExports = exportIds != null && !exportIds.isEmpty();
        boolean dstExists = false;
        if (Files.isDirectory(dstDir)) {
            Directory checkDir = FSDirectory.open(dstDir);
            try {
                dstExists = DirectoryReader.indexExists(checkDir);
            } finally {
                checkDir.close();
            }
        }
        if (!hasDeletes && !hasExports) {
            if (!dstExists) {
                return 0L;
            }
            Directory rdDir = FSDirectory.open(dstDir);
            try (DirectoryReader r = DirectoryReader.open(rdDir)) {
                return r.numDocs();
            } finally {
                rdDir.close();
            }
        }
        Path srcPath = home.resolve("database").resolve("store").resolve(storeName);
        final int dstMajor = dstExists ? readIndexMajor(dstDir) : readIndexMajor(srcPath);

        Directory srcFs = null;
        DirectoryReader srcReader = null;
        List<CodecReader> slices = new ArrayList<CodecReader>();
        try {
            if (hasExports && Files.isDirectory(srcPath)) {
                srcFs = FSDirectory.open(srcPath);
                if (DirectoryReader.indexExists(srcFs)) {
                    srcReader = DirectoryReader.open(srcFs);
                    for (LeafReaderContext ctx : srcReader.leaves()) {
                        LeafReader leaf = ctx.reader();
                        int maxDoc = leaf.maxDoc();
                        if (maxDoc <= 0) {
                            continue;
                        }
                        Terms terms = leaf.terms(keyField);
                        if (terms == null) {
                            continue;
                        }
                        TermsEnum te = terms.iterator();
                        Bits origLive = leaf.getLiveDocs();
                        FixedBitSet liveSet = new FixedBitSet(maxDoc);
                        PostingsEnum postings = null;
                        for (String idStr : exportIds) {
                            if (te.seekExact(new BytesRef(idStr))) {
                                postings = te.postings(postings, PostingsEnum.NONE);
                                int doc;
                                while ((doc = postings.nextDoc()) != DocIdSetIterator.NO_MORE_DOCS) {
                                    if (origLive == null || origLive.get(doc)) {
                                        liveSet.set(doc);
                                    }
                                }
                            }
                        }
                        final int kept = liveSet.cardinality();
                        if (kept == 0) {
                            continue;
                        }
                        final CodecReader cr = (leaf instanceof CodecReader)
                                ? (CodecReader) leaf
                                : SlowCodecReaderWrapper.wrap(leaf);
                        slices.add(new FilterCodecReader(cr) {
                            @Override
                            public Bits getLiveDocs() {
                                return liveSet;
                            }

                            @Override
                            public int numDocs() {
                                return kept;
                            }

                            @Override
                            public LeafMetaData getMetaData() {
                                return metaDataWithMajor(cr.getMetaData(), dstMajor);
                            }

                            @Override
                            public IndexReader.CacheHelper getCoreCacheHelper() {
                                return null;
                            }

                            @Override
                            public IndexReader.CacheHelper getReaderCacheHelper() {
                                return null;
                            }
                        });
                    }
                }
            }
            if (!dstExists && slices.isEmpty()) {
                return 0L;
            }
            if (dstExists && !hasDeletes && slices.isEmpty()) {
                Directory rdDir = FSDirectory.open(dstDir);
                try (DirectoryReader r = DirectoryReader.open(rdDir)) {
                    return r.numDocs();
                } finally {
                    rdDir.close();
                }
            }
            Files.createDirectories(dstDir);
            IndexWriterConfig cfg = new IndexWriterConfig(analyzers());
            if (!dstExists) {
                cfg.setIndexCreatedVersionMajor(dstMajor);
            }
            cfg.setRAMBufferSizeMB(64.0);
            TieredMergePolicy mp = new TieredMergePolicy();
            mp.setMaxMergeAtOnce(20);
            mp.setSegmentsPerTier(20.0);
            mp.setFloorSegmentMB(8.0);
            cfg.setMergePolicy(mp);
            Codec c = codec();
            if (c != null) {
                cfg.setCodec(c);
            }
            Directory dstFs = FSDirectory.open(dstDir);
            try {
                try (IndexWriter outWriter = new IndexWriter(dstFs, cfg)) {
                    if (dstExists && hasDeletes) {
                        Term[] delTerms = new Term[deleteIds.size()];
                        for (int i = 0; i < deleteIds.size(); i++) {
                            delTerms[i] = new Term(keyField, deleteIds.get(i));
                        }
                        outWriter.deleteDocuments(delTerms);
                    }
                    if (!slices.isEmpty()) {
                        outWriter.addIndexes(slices.toArray(new CodecReader[0]));
                    }
                    outWriter.commit();
                }
                if (DirectoryReader.indexExists(dstFs)) {
                    try (DirectoryReader r = DirectoryReader.open(dstFs)) {
                        return r.numDocs();
                    }
                }
                return 0L;
            } finally {
                dstFs.close();
            }
        } finally {
            if (srcReader != null) {
                try {
                    srcReader.close();
                } catch (Exception ignored) {
                }
            }
            if (srcFs != null) {
                try {
                    srcFs.close();
                } catch (Exception ignored) {
                }
            }
        }
    }

    private Map<String, Object> updateCustomStore(Map<String, Object> req) throws IOException {
        closeWriters();
        closeReaders();
        Path vaultRoot = Paths.get(asString(req.get("vault_store_dir")));
        Files.createDirectories(vaultRoot);
        List<String> deletePageBookIds = toIdStrings(asList(req.get("delete_page_book_ids")));
        List<String> exportPageBookIds = toIdStrings(asList(req.get("export_page_book_ids")));
        List<String> deleteMetaBookIds = toIdStrings(asList(req.get("delete_meta_book_ids")));
        List<String> exportMetaBookIds = toIdStrings(asList(req.get("export_meta_book_ids")));
        List<String> deleteAuthorIds = toIdStrings(asList(req.get("delete_author_ids")));
        List<String> exportAuthorIds = toIdStrings(asList(req.get("export_author_ids")));
        Map<String, Object> counts = new LinkedHashMap<String, Object>();
        counts.put("page", Long.valueOf(updateOneStore("page", "book_key", deletePageBookIds, exportPageBookIds, vaultRoot)));
        counts.put("title", Long.valueOf(updateOneStore("title", "book_key", deletePageBookIds, exportPageBookIds, vaultRoot)));
        counts.put("book", Long.valueOf(updateOneStore("book", "id", deleteMetaBookIds, exportMetaBookIds, vaultRoot)));
        counts.put("s_book", Long.valueOf(updateOneStore("s_book", "id", deleteMetaBookIds, exportMetaBookIds, vaultRoot)));
        counts.put("author", Long.valueOf(updateOneStore("author", "id", deleteAuthorIds, exportAuthorIds, vaultRoot)));
        counts.put("s_author", Long.valueOf(updateOneStore("s_author", "id", deleteAuthorIds, exportAuthorIds, vaultRoot)));
        codec(); // ensure codecName is populated
        Map<String, Object> resp = new LinkedHashMap<String, Object>();
        resp.put("counts", counts);
        resp.put("lucene", luceneVersion());
        resp.put("codec", codecName);
        return resp;
    }

    private Map<String, Object> exportCustomStore(Map<String, Object> req) throws IOException {
        closeWriters();
        closeReaders();
        Path outRoot = Paths.get(asString(req.get("out_dir")));
        Files.createDirectories(outRoot);
        List<String> bookIds = toIdStrings(asList(req.get("book_ids")));
        List<String> authorIds = toIdStrings(asList(req.get("author_ids")));
        Map<String, Object> counts = new LinkedHashMap<String, Object>();
        counts.put("page", Long.valueOf(exportOneStore("page", "book_key", bookIds, outRoot)));
        counts.put("title", Long.valueOf(exportOneStore("title", "book_key", bookIds, outRoot)));
        counts.put("book", Long.valueOf(exportOneStore("book", "id", bookIds, outRoot)));
        counts.put("s_book", Long.valueOf(exportOneStore("s_book", "id", bookIds, outRoot)));
        counts.put("author", Long.valueOf(exportOneStore("author", "id", authorIds, outRoot)));
        counts.put("s_author", Long.valueOf(exportOneStore("s_author", "id", authorIds, outRoot)));
        codec(); // ensure codecName is populated
        Map<String, Object> resp = new LinkedHashMap<String, Object>();
        resp.put("counts", counts);
        resp.put("lucene", luceneVersion());
        resp.put("codec", codecName);
        return resp;
    }

    private Map<String, Object> mergeCustomStore(Map<String, Object> req) throws IOException {
        closeReaders();
        Path srcRoot = Paths.get(asString(req.get("src_dir")));
        if (!Files.isDirectory(srcRoot)) {
            throw new IllegalArgumentException("vault store dir not found: " + srcRoot);
        }
        String[] stores = new String[]{"page", "title", "book", "s_book", "author", "s_author"};
        List<String> validStores = new ArrayList<String>();
        for (String name : stores) {
            Path p = srcRoot.resolve(name);
            if (!Files.isDirectory(p)) {
                continue;
            }
            Directory d = FSDirectory.open(p);
            try {
                if (DirectoryReader.indexExists(d)) {
                    validStores.add(name);
                }
            } finally {
                d.close();
            }
        }
        if (validStores.isEmpty()) {
            throw new IllegalArgumentException("no valid vault Lucene stores in: " + srcRoot);
        }
        // قراءة رقم الجيل الرئيس (major) لكل فهرس هدف قبل فتح الكتّاب لضمان مطابقة 9<->10 في الاتجاهين
        closeWriters();
        Map<String, Integer> targetMajors = new HashMap<String, Integer>();
        for (String name : validStores) {
            Path dstStore = home.resolve("database").resolve("store").resolve(name);
            targetMajors.put(name, Integer.valueOf(readIndexMajor(dstStore)));
        }
        // حذف الوثائق السابقة لنفس أرقام الكتب والمؤلفين المضافة لضمان عدم التكرار
        deleteBooks(req);
        Map<String, Object> counts = new LinkedHashMap<String, Object>();
        List<String> modes = new ArrayList<String>();
        for (String name : validStores) {
            Path p = srcRoot.resolve(name);
            final int targetMajor = targetMajors.get(name).intValue();
            Directory srcDir = FSDirectory.open(p);
            try {
                int docCount = 0;
                DirectoryReader r = DirectoryReader.open(srcDir);
                try {
                    docCount = r.numDocs();
                } finally {
                    r.close();
                }
                if (docCount > 0) {
                    try {
                        writer(name).addIndexes(srcDir);
                        modes.add(name + ":direct");
                    } catch (IllegalArgumentException verErr) {
                        DirectoryReader r2 = DirectoryReader.open(srcDir);
                        try {
                            List<CodecReader> upgraded = new ArrayList<CodecReader>();
                            for (LeafReaderContext ctx : r2.leaves()) {
                                LeafReader leaf = ctx.reader();
                                if (leaf.numDocs() <= 0) {
                                    continue;
                                }
                                final CodecReader cr = (leaf instanceof CodecReader)
                                        ? (CodecReader) leaf
                                        : SlowCodecReaderWrapper.wrap(leaf);
                                final Bits origLive = leaf.getLiveDocs();
                                final int leafNumDocs = leaf.numDocs();
                                upgraded.add(new FilterCodecReader(cr) {
                                    @Override
                                    public Bits getLiveDocs() {
                                        return origLive;
                                    }

                                    @Override
                                    public int numDocs() {
                                        return leafNumDocs;
                                    }

                                    @Override
                                    public LeafMetaData getMetaData() {
                                        return metaDataWithMajor(cr.getMetaData(), targetMajor);
                                    }

                                    @Override
                                    public IndexReader.CacheHelper getCoreCacheHelper() {
                                        return null;
                                    }

                                    @Override
                                    public IndexReader.CacheHelper getReaderCacheHelper() {
                                        return null;
                                    }
                                });
                            }
                            if (!upgraded.isEmpty()) {
                                writer(name).addIndexes(upgraded.toArray(new CodecReader[0]));
                            }
                            modes.add(name + ":adapted->" + targetMajor);
                        } finally {
                            r2.close();
                        }
                    }
                }
                counts.put(name, Integer.valueOf(docCount));
            } finally {
                srcDir.close();
            }
        }
        for (IndexWriter w : writers.values()) {
            w.commit();
        }
        Map<String, Object> resp = new LinkedHashMap<String, Object>();
        resp.put("counts", counts);
        resp.put("merged_stores", validStores);
        resp.put("merge_modes", modes);
        return resp;
    }

    private void deleteBooks(Map<String, Object> req) throws IOException {
        List<Object> bookIds = asList(req.get("book_ids"));
        if (!bookIds.isEmpty()) {
            Term[] bookKeyTerms = new Term[bookIds.size()];
            Term[] idTerms = new Term[bookIds.size()];
            for (int i = 0; i < bookIds.size(); i++) {
                String bid = String.valueOf(asLong(bookIds.get(i)));
                bookKeyTerms[i] = new Term("book_key", bid);
                idTerms[i] = new Term("id", bid);
            }
            writer("page").deleteDocuments(bookKeyTerms);
            writer("title").deleteDocuments(bookKeyTerms);
            writer("book").deleteDocuments(idTerms);
            writer("s_book").deleteDocuments(idTerms);
        }
        List<Object> authorIds = asList(req.get("author_ids"));
        if (!authorIds.isEmpty()) {
            Term[] aidTerms = new Term[authorIds.size()];
            for (int i = 0; i < authorIds.size(); i++) {
                aidTerms[i] = new Term("id", String.valueOf(asLong(authorIds.get(i))));
            }
            writer("author").deleteDocuments(aidTerms);
            writer("s_author").deleteDocuments(aidTerms);
        }
    }

    private void deleteBook(Map<String, Object> req) throws IOException {
        String bookId = String.valueOf(asLong(req.get("book_id")));
        writer("page").deleteDocuments(new Term("book_key", bookId));
        writer("title").deleteDocuments(new Term("book_key", bookId));
        writer("book").deleteDocuments(new Term("id", bookId));
        writer("s_book").deleteDocuments(new Term("id", bookId));
        Long deleteAuthorId = asLong(req.get("delete_author_id"));
        if (deleteAuthorId != null) {
            String aid = String.valueOf(deleteAuthorId);
            writer("author").deleteDocuments(new Term("id", aid));
            writer("s_author").deleteDocuments(new Term("id", aid));
        }
    }

    // ------------------------------------------------------------------
    // قراءة الوثائق والآيات
    // ------------------------------------------------------------------
    private Document storedDocument(DirectoryReader reader, int docId) throws Exception {
        try {
            return reader.storedFields().document(docId);
        } catch (NoSuchMethodError olderLucene) {
            Method m = reader.getClass().getMethod("document", int.class);
            return (Document) m.invoke(reader, docId);
        }
    }

    private Map<String, Object> readDoc(Map<String, Object> req) throws Exception {
        String store = asString(req.get("store"));
        String docId = asString(req.get("doc_id"));
        List<Object> fields = asList(req.get("fields"));
        boolean reopen = Boolean.TRUE.equals(req.get("reopen"));
        DirectoryReader reader = readers.get(store);
        if (reopen && reader != null) {
            try {
                reader.close();
            } catch (Exception ignored) {
            }
            readers.remove(store);
            reader = null;
        }
        if (reader == null) {
            Path path = home.resolve("database").resolve("store").resolve(store);
            if (!Files.isDirectory(path)) {
                return null;
            }
            Directory dir = FSDirectory.open(path);
            reader = DirectoryReader.open(dir);
            readers.put(store, reader);
        }
        IndexSearcher searcher = new IndexSearcher(reader);
        TopDocs hits = searcher.search(new TermQuery(new Term("id", docId)), 1);
        if (hits.scoreDocs.length == 0) {
            return null;
        }
        Document doc = storedDocument(reader, hits.scoreDocs[0].doc);
        Map<String, Object> out = new LinkedHashMap<String, Object>();
        for (Object f : fields) {
            String name = String.valueOf(f);
            out.put(name, doc.get(name));
        }
        return out;
    }

    private Map<String, Object> readAya() throws Exception {
        Path path = home.resolve("database").resolve("store").resolve("aya");
        List<Object> verses = new ArrayList<Object>();
        DirectoryReader reader = DirectoryReader.open(FSDirectory.open(path));
        try {
            for (int i = 0; i < reader.maxDoc(); i++) {
                Document doc = storedDocument(reader, i);
                String id = doc.get("id");
                if (id == null) {
                    throw new IllegalStateException("aya doc without id at " + i);
                }
                verses.add(Arrays.<Object>asList(Long.valueOf(id.trim()), doc.get("body")));
            }
        } finally {
            reader.close();
        }
        Map<String, Object> data = new LinkedHashMap<String, Object>();
        data.put("verses", verses);
        Path tmp = Files.createTempFile("shamela_aya_", ".json");
        try (BufferedWriter w = Files.newBufferedWriter(tmp, StandardCharsets.UTF_8)) {
            w.write(Json.write(data));
        }
        Map<String, Object> resp = new LinkedHashMap<String, Object>();
        resp.put("file", tmp.toString());
        resp.put("count", verses.size());
        return resp;
    }

    // ------------------------------------------------------------------
    // الأوامر
    // ------------------------------------------------------------------
    @SuppressWarnings("unchecked")
    private void init(Map<String, Object> req) throws IOException {
        closeWriters();
        closeReaders();
        home = Paths.get(asString(req.get("home")));
        Map<String, List<String>> rootsDb = new HashMap<String, List<String>>();
        String rootsFile = asString(req.get("roots_file"));
        if (rootsFile != null && !rootsFile.isEmpty()) {
            String text = new String(Files.readAllBytes(Paths.get(rootsFile)), StandardCharsets.UTF_8);
            Map<String, Object> data = (Map<String, Object>) Json.parse(text);
            Map<String, Object> roots = (Map<String, Object>) data.get("roots");
            if (roots != null) {
                for (Map.Entry<String, Object> e : roots.entrySet()) {
                    Object v = e.getValue();
                    rootsDb.put(e.getKey(),
                            v == null ? null : Arrays.asList(String.valueOf(v).split(",")));
                }
            }
        }
        stemStore = new StemStoreImpl(rootsDb);
        wrapper = null;
        initialized = true;
    }

    private Map<String, Object> dispatch(Map<String, Object> req) throws Exception {
        String cmd = asString(req.get("cmd"));
        Map<String, Object> resp = new LinkedHashMap<String, Object>();
        resp.put("ok", Boolean.TRUE);
        if ("ping".equals(cmd)) {
            codec(); // ليعرف ping الـ Codec المتاح حتى قبل init
            resp.put("java_version", System.getProperty("java.version"));
            resp.put("os_arch", System.getProperty("os.arch"));
            resp.put("lucene", luceneVersion());
            resp.put("codec", codecName);
            resp.put("initialized", initialized);
            return resp;
        }
        if ("init".equals(cmd)) {
            init(req);
            return resp;
        }
        if ("close".equals(cmd)) {
            closeWriters();
            closeReaders();
            resp.put("new_roots", stemStore == null
                    ? Collections.emptyList() : stemStore.drainNewRoots());
            return resp;
        }
        if (!initialized) {
            throw new IllegalStateException("bridge not initialized (send init first)");
        }
        if ("index_book".equals(cmd)) {
            indexBook(req);
        } else if ("clone_book".equals(cmd)) {
            resp.putAll(cloneBook(req));
        } else if ("export_custom_store".equals(cmd)) {
            resp.putAll(exportCustomStore(req));
        } else if ("update_custom_store".equals(cmd)) {
            resp.putAll(updateCustomStore(req));
        } else if ("merge_custom_store".equals(cmd)) {
            resp.putAll(mergeCustomStore(req));
        } else if ("set_options".equals(cmd)) {
            if (req.containsKey("skip_alkhalil") && stemStore != null) {
                stemStore.setSkipAlkhalil(Boolean.TRUE.equals(req.get("skip_alkhalil")));
            }
        } else if ("delete_book".equals(cmd)) {
            deleteBook(req);
        } else if ("delete_books".equals(cmd)) {
            deleteBooks(req);
        } else if ("commit".equals(cmd)) {
            for (IndexWriter w : writers.values()) {
                w.commit();
            }
            resp.put("new_roots", stemStore.drainNewRoots());
        } else if ("rollback".equals(cmd)) {
            for (IndexWriter w : writers.values()) {
                try {
                    w.rollback();
                } catch (Exception ignored) {
                }
            }
            writers.clear();
            // الجذور الجديدة لا تُنسى مع التراجع (كما في الأصل: إدخالات S2.db لا تتراجع)
        } else if ("read_doc".equals(cmd)) {
            resp.put("doc", readDoc(req));
        } else if ("read_aya".equals(cmd)) {
            resp.putAll(readAya());
        } else {
            throw new IllegalArgumentException("unknown cmd: " + cmd);
        }
        return resp;
    }

    // ------------------------------------------------------------------
    // مساعدات تحويل قيم JSON
    // ------------------------------------------------------------------
    @SuppressWarnings("unchecked")
    private static Map<String, Object> asMap(Object v) {
        return v instanceof Map ? (Map<String, Object>) v : null;
    }

    @SuppressWarnings("unchecked")
    private static List<Object> asList(Object v) {
        return v instanceof List ? (List<Object>) v : Collections.<Object>emptyList();
    }

    private static String asString(Object v) {
        return v == null ? null : String.valueOf(v);
    }

    private static Long asLong(Object v) {
        if (v == null) {
            return null;
        }
        if (v instanceof Number) {
            return ((Number) v).longValue();
        }
        return Long.valueOf(String.valueOf(v).trim());
    }

    // ------------------------------------------------------------------
    // الحلقة الرئيسة: سطر طلب -> سطر استجابة
    // ------------------------------------------------------------------
    public static void main(String[] args) throws Exception {
        PrintStream protocol = new PrintStream(System.out, false, "UTF-8");
        // أي طباعة من المكتبات تذهب إلى stderr حتى لا تفسد بروتوكول stdout
        System.setOut(new PrintStream(System.err, true, "UTF-8"));
        BufferedReader in = new BufferedReader(
                new InputStreamReader(System.in, StandardCharsets.UTF_8), 65536);
        ShamelaIndexer indexer = new ShamelaIndexer();
        try {
            String line;
            while ((line = in.readLine()) != null) {
                if (line.trim().isEmpty()) {
                    continue;
                }
                Map<String, Object> resp;
                boolean close = false;
                try {
                    @SuppressWarnings("unchecked")
                    Map<String, Object> req = (Map<String, Object>) Json.parse(line);
                    close = "close".equals(req.get("cmd"));
                    resp = indexer.dispatch(req);
                } catch (Throwable e) {
                    resp = new LinkedHashMap<String, Object>();
                    resp.put("ok", Boolean.FALSE);
                    resp.put("error", e.getClass().getSimpleName() + ": " + e.getMessage());
                }
                protocol.print(Json.write(resp));
                protocol.print('\n');
                protocol.flush();
                if (close) {
                    break;
                }
            }
        } finally {
            indexer.shutdownPool();
            indexer.closeWriters();
            indexer.closeReaders();
        }
    }
}
