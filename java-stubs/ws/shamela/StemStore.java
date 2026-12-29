package ws.shamela;

import java.util.Set;

/**
 * COMPILE-ONLY STUB — not part of the shipped program.
 *
 * This file exists solely so the bridge (java/ShamelaIndexer.java) can be
 * compiled in CI, where no Shamela installation is present. It declares the
 * real signature of ws.shamela.StemStore as verified against
 * shamela-misc-2.0.0.jar. It must NEVER be packaged into
 * shamela_indexer.jar (only tool/*.class goes in; the build verifies this
 * with `jar tf`). At runtime the real class is loaded from the user's own
 * Shamela folder.
 */
public interface StemStore {
    Set<String> findRoots(String token);

    void saveRoots(String token, Set<String> roots);
}
