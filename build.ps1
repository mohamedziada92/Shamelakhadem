# ShamelaBooksTool build script (Windows)
#
# Builds shamela_indexer.jar (pure-Java Lucene bridge) and KhadimAlShamela_v1.40.exe
# (single-file, 32-bit, Python 3.8) ready for GitHub Releases.
#
# Prerequisites on the build machine:
#   - JDK 21 or newer on PATH (javac + jar) - build-time only. Shamela's own
#     jars (shamela-misc, lucene-core 10.5.2) are compiled with Java 21
#     (class file major 65), so an older javac cannot read them; the bridge
#     itself is still compiled with --release 11 (see below).
#   - Python 3.8.10 32-bit with: access-parser, pypdf, python-bidi, pyinstaller
#     (Python 3.8 is the last release supporting Windows 7 SP1; a 32-bit build
#      runs on both 32-bit and 64-bit Windows)
#   - A Shamela 4 folder, used ONLY as the compile classpath for the bridge
#     (its jars are never copied into this repo or into the .exe)
#
# Usage:
#   powershell -ExecutionPolicy Bypass -File build.ps1 -ShamelaHome "C:\path\to\shamela4"
#   powershell -ExecutionPolicy Bypass -File build.ps1 -ShamelaHome "C:\path\to\shamela4" -PythonExe "C:\Python38-32\python.exe"
#   Add -SkipJar or -SkipExe to build only one part.
#
# After building, verify with:
#   .\dist\KhadimAlShamela_v1.40.exe --self-test --home "C:\path\to\shamela4"

param(
    [Parameter(Mandatory = $true)]
    [string]$ShamelaHome,
    [string]$PythonExe = "python",
    [switch]$SkipJar,
    [switch]$SkipExe
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $Root

if (-not $SkipJar) {
    # --- locate Shamela Lucene jars (compile classpath only) ---
    $luceneRoot = Join-Path $ShamelaHome "app\lucene"
    $jarDir = Get-ChildItem -Path $luceneRoot -Directory |
        Where-Object { Get-ChildItem -Path $_.FullName -Filter "lucene-core-*.jar" } |
        Sort-Object Name -Descending |
        Select-Object -First 1
    if (-not $jarDir) {
        throw "No Lucene jars found under $luceneRoot (expected app\lucene\<version>\lucene-core-*.jar)"
    }
    $jars = Get-ChildItem -Path $jarDir.FullName -Filter "*.jar" | ForEach-Object { $_.FullName }
    $classpath = $jars -join ";"
    Write-Host "Lucene compile classpath: $($jarDir.FullName) ($($jars.Count) jars)"

    $classesDir = Join-Path $Root "build\classes"
    New-Item -ItemType Directory -Force -Path $classesDir | Out-Null

    # --release 11: bytecode runs on Shamela's 32-bit Java 19 and 64-bit Java 21/25 alike
    & javac --release 11 -encoding UTF-8 -cp $classpath -d $classesDir "java\ShamelaIndexer.java"
    if ($LASTEXITCODE -ne 0) { throw "javac failed with exit code $LASTEXITCODE" }

    # Package ONLY the tool/ package: no ws/shamela classes and no Lucene
    # classes may ever enter shamela_indexer.jar (they load at runtime from
    # the user's own Shamela folder).
    & jar --create --file "shamela_indexer.jar" --main-class tool.ShamelaIndexer -C $classesDir tool
    if ($LASTEXITCODE -ne 0) { throw "jar failed with exit code $LASTEXITCODE" }

    # Hard check: reject the build if any class outside tool/ slipped in.
    $jarEntries = & jar tf "shamela_indexer.jar"
    if ($LASTEXITCODE -ne 0) { throw "jar tf failed with exit code $LASTEXITCODE" }
    $badEntries = $jarEntries | Where-Object {
        $_ -like "*.class" -and $_ -notlike "tool/*"
    }
    if ($badEntries) {
        throw ("shamela_indexer.jar must contain tool/*.class only; found: " +
               ($badEntries -join ", "))
    }
    Write-Host "jar contents verified: tool/*.class only"

    $jarSize = (Get-Item "shamela_indexer.jar").Length
    Write-Host "Built shamela_indexer.jar ($jarSize bytes)"
}

if (-not $SkipExe) {
    if (-not (Test-Path "shamela_indexer.jar")) {
        throw "shamela_indexer.jar not found; build it first (run without -SkipJar)"
    }
    $verMatch = Select-String -Path "add_book_universal.py" -Pattern 'APP_VERSION\s*=\s*"([^"]+)"' | Select-Object -First 1
    $exeName = if ($verMatch) { "KhadimAlShamela_v$($verMatch.Matches[0].Groups[1].Value)" } else { "KhadimAlShamela" }
    if (Test-Path "dist") {
        Get-ChildItem -Path "dist\*" -Include "KhadimAlShamela*.exe","ShamelaBooksTool*.exe" -File -ErrorAction SilentlyContinue | ForEach-Object {
            $item = $_
            try {
                Remove-Item $item.FullName -Force -ErrorAction Stop
            } catch {
                if ($item.BaseName -eq $exeName) { throw }
                Write-Warning "Skipped removing locked older exe: $($item.Name)"
            }
        }
    }
    # Note: PyInstaller's --clean flag is intentionally omitted; it only clears
    # PyInstaller's own build cache inside this folder and can be added back
    # manually if a stale cache is ever suspected.
    & $PythonExe -m PyInstaller --noconfirm --onefile --windowed --name $exeName `
        --add-data "shamela_indexer.jar;." `
        --collect-all access_parser --collect-all pypdf --collect-all bidi `
        --hidden-import tkinter --hidden-import tkinter.ttk --hidden-import tkinter.filedialog `
        --hidden-import tkinter.messagebox --hidden-import tkinter.simpledialog `
        add_book_universal.py
    if ($LASTEXITCODE -ne 0) { throw "PyInstaller failed with exit code $LASTEXITCODE" }
    Write-Host "Built dist\$exeName.exe"
    Write-Host "Verify: .\dist\$exeName.exe --self-test --home `"$ShamelaHome`""
}
