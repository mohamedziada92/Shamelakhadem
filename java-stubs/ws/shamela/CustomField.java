package ws.shamela;

import org.apache.lucene.document.Field;
import org.apache.lucene.index.IndexableFieldType;

/**
 * COMPILE-ONLY STUB — not part of the shipped program.
 *
 * Declares the real constructor signatures of ws.shamela.CustomField as
 * verified against shamela-misc-2.0.0.jar, so the bridge can be compiled
 * in CI without a Shamela installation. Never packaged into
 * shamela_indexer.jar; at runtime the real class loads from the user's
 * own Shamela folder.
 */
public class CustomField extends Field {

    public CustomField(String name, int value, IndexableFieldType type) {
        super(name, type);
        setIntValue(value);
    }

    public CustomField(String name, CharSequence value, IndexableFieldType type) {
        super(name, type);
        setStringValue(value == null ? "" : value.toString());
    }
}
