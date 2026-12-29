package ws.shamela;

import java.util.HashMap;
import java.util.LinkedHashSet;

import org.apache.lucene.analysis.Analyzer;
import org.apache.lucene.analysis.core.WhitespaceTokenizer;

/**
 * COMPILE-ONLY STUB — not part of the shipped program.
 *
 * Declares the real constructor signature of ws.shamela.CustomAnalyzer as
 * verified against shamela-misc-2.0.0.jar, so the bridge can be compiled
 * in CI without a Shamela installation. Never packaged into
 * shamela_indexer.jar; at runtime the real class loads from the user's
 * own Shamela folder.
 */
public class CustomAnalyzer extends Analyzer {

    public CustomAnalyzer(String mode,
                          LinkedHashSet<HashMap<String, String>> charMaps,
                          LinkedHashSet<HashMap<String, String>> replacements) {
        // compile-only stub: no behavior
    }

    @Override
    protected TokenStreamComponents createComponents(String fieldName) {
        return new TokenStreamComponents(new WhitespaceTokenizer());
    }
}
