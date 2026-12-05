# elm2smt

An executable semantics for a subset of HL7 Clinical Quality Language (CQL) in the Z3 SMT solver, and a differential-testing harness for CQL engines. The translator reads the compiled form of CQL libraries (ELM, JSON) and turns each expression definition into Z3 terms. It models nulls (three-valued Kleene logic), date and time with calendar arithmetic, intervals, lists, tuples, single-source queries and the FHIR R4 type system. It provides:

- **Proof interface:** property proofs, equivalence of two definitions and relational properties (monotonicity, null safety). A counterexample is replayed on a CQL engine.
- **Differential validation of the translation:** the translator's results are compared with CQL engines on the same inputs.
- **Conformance measurement:** agreement with the official `cql-tests` suite.
- **Mutation framework:** mutants are generated on ELM; equivalent mutants are removed with Z3.
- **Engine comparison:** the same input vectors are evaluated by the translator (as the oracle) and by four independent engine lineages (cqf-js, cql-execution, google/cql, Blaze). Every mismatch is attributed to a named pattern or counted as unexplained.
- **Smoke test:** a Docker setup for HAPI FHIR and Blaze with single-expression tests.

The CQL files in this repository are operator tests and abstract toy examples; they contain no clinical content.

Identifiers, code comments and console output are in Turkish. This README documents installation, files and commands in English.

## Installation

- **Python 3.11:**
  ```
  python3.11 -m venv smt/.venv            # Windows: py -3.11 -m venv smt\.venv
  smt/.venv/bin/pip install -r smt/requirements.txt
  ```
- **Node 24:** run `npm ci` in `smt/cql2elm/`.
  - Dependencies: `@cqframework/cql` 5.8.0 (JavaScript build of the CQL-to-ELM translator), `cql-execution` 3.3.2 and `cql-exec-fhir` 2.2.0 (FHIR R4 data source; the FHIR 4.0.1 ModelInfo is also read from this package).
  - Java is not needed.
- **Another `cql-execution` version** (optional): set the `CQLJS_MODUL` environment variable to that package's folder, e.g. `.../node_modules/cql-execution`.
- **Third engine, google/cql** (optional; `--motor google-cql`): an independent engine written in Go, with its own parser; it does not use ELM. The adapter is in `smt/gcql/`. It is built with Docker, so Go is not needed (`smt/gcql/README.md`). The binary path can be changed with the `GCQL_MOTOR` environment variable.
- **Fourth engine, Blaze** (optional; `--motor blaze`): a FHIR server with its own CQL engine, started with `docker/compose.yaml`.
- **Official test suite** (only for `cql_tests_uyum.py`): [`cqframework/cql-tests`](https://github.com/cqframework/cql-tests).

## Files

| File | Purpose |
|---|---|
| `smt/cql2elm/cql_arac.mjs` | CQL-to-ELM translation (`cevir`) and evaluation on a reference engine (`degerlendir`; `motor`: `cqf-js` or `cql-execution`) |
| `smt/cql2elm/cqljs_motor.mjs` | cql-execution adapter (`CodeService` for fixed value sets) |
| `smt/cql2elm/testpaketi.mjs` | Translates the `cql-tests` suite and evaluates it on both JS engines |
| `smt/cevirici/elm2smt.py` | ELM to Z3: `Cevirici(elm_dizini, kutuphane, soyut=("Girdi","Data"), ek="", ortak=(), uyum="spec"\|"cqf-js", k=3, degerkumeleri=None, bilinmeyen_degerkumesi="hata"\|"uf", zaman_araligi=None)` |
| `smt/cevirici/kanit.py` | `kanitla` (prove), `esdeger` (equivalence), `fark`, `iki_kopya`, `gecerli_kalmali`, `yeniden_oynat` (replay); `KLINIK_ZAMAN` (data-domain assumption for timestamps, 1900–2199) |
| `smt/cevirici/ceviri_dogrulama.py` | Differential validation: scalar operators, time and error semantics (`OpT0`–`OpT2`) |
| `smt/cevirici/ceviri_dogrulama_t23.py` | Differential validation: lists, tuples, Code, value sets, queries, interval relations (`OpT3`) |
| `smt/cevirici/ceviri_dogrulama_t4.py` | Differential validation: string operations (`OpT4`); sorts mismatches into named engine–specification divergence patterns and counts the unexplained ones |
| `smt/cevirici/ceviri_dogrulama_t5.py` | Differential validation: date operations (`OpT5`: Date, calendar arithmetic, duration and difference, age, `Today`, DateTime calendar operations); the evaluation time is passed to the engine per case; mismatches are sorted into named patterns |
| `smt/cevirici/takvim_testi.py` | Tests the calendar core (day number to year/month/day and back, adding years and months, durations, week numbers) against Python `datetime` and the examples in CQL Appendix H |
| `smt/cevirici/fhir_model.py` | FHIR 4.0.1 ModelInfo reader: fields merged along inheritance, System types of primitive classes, subtype tests |
| `smt/cevirici/fhir_dogrulama.py` | Differential validation of the FHIR type abstraction (`OpFhir`): free-variable assignment to FHIR R4 Bundle to cql-execution with cql-exec-fhir |
| `smt/cevirici/fhir_mutant.py` | Harness sensitivity: injects a deliberate fault into the translator (`M1`–`M5`: choice types, conversion to a choice type, overload resolution, constant-branch pruning) and runs `fhir_dogrulama.py` |
| `smt/cevirici/cekirdek_mutant.py` | Harness sensitivity for the core translation: injects one of 15 faults (`M1`–`M15`: Kleene logic, list membership, interval bounds and errors, messages, `singleton from`, string operations, calendar arithmetic, date range errors), runs the library that exercises the rule on two engines with all patterns active and compares with a run without the fault; `ozetle` reclassifies existing outputs and lists definition-level differences for runs without unexplained mismatches |
| `smt/cevirici/siniflandir_t23.py` | Sorts `OpT3` mismatches into named engine–specification divergence patterns |
| `smt/cevirici/cql_tests_uyum.py` | Conformance with `cql-tests` (1.5.3 and 2.0 targets) |
| `smt/cevirici/mutasyon.py` | Mutation analysis: mutant generation, equivalent-mutant removal, test baselines, property proofs and table equivalence |
| `smt/cevirici/rapor.py` | Summary table from validation results |
| `smt/cevirici/ornek_kanit.py` | Demonstration on toy examples: proof, equivalence, monotonicity and replay |
| `smt/cevirici/fhir_bundle.py` | Counterexample to FHIR R4 Bundle (according to a mapping file); round-trip test of the data layer; end-to-end replay on FHIR data |
| `smt/cevirici/testler/cql/` | Stub data interfaces (`Girdi`, `Girdi3`, `GirdiS`, `GirdiT`), operator tests (`OpT0`–`OpT5`, `OpFhir`), toy properties (`OpOzellik`), abstract decision logic for mutation (`MutKarar`, `MutOzellik`, `MutTablo`), a toy FHIR data layer and its mapping (`VeriFhir.cql`, `VeriFhir.esleme.json`) |
| `smt/derlem/elm_dugum_sayimi.py` | Counts ELM nodes in FHIR packages and the subset's coverage (v0.1, and v0.2 with string abstraction) |
| `smt/derlem/anlamsal_kapsam.py` | Semantic coverage: recompiles the CQL sources in a package, runs the translator on every expression definition and classifies each definition as full, abstracted or outside the subset (with the reason) |
| `smt/gcql/main.go`, `go.mod`, `go.sum` | google/cql adapter: the same request/response format as `cql_arac.mjs degerlendir`; value sets through an in-memory FHIR provider; per-definition retry on error |
| `smt/blaze/blaze_motor.py` | Blaze adapter (`ceviri_dogrulama.py --motor blaze`; base URL `BLAZE_URL`). The `$cql` operation takes a single expression and no custom includes, so each (definition, case) pair is expanded into a self-contained expression. Input mode `BLAZE_GIRDI`: `sabit` (inputs as literals; the compile-time constant-folding path) or `opak` (each input behind a condition the compiler cannot fold; the run-time path). Valueless `return` parameters are read with `ToString` |
| `deneyler/yol_a/uc_motor_kahin.py` | Oracle versus engine majority vote on the same vectors: cqf-js, cql-execution, google/cql (with `--blaze`, also Blaze). Each divergent (case, definition) pair is classified as majority right, majority wrong, no majority or common error |
| `deneyler/yol_a/a30_beta.py` | Majority vote with cql-execution 4.0.0-beta.1 in place of the stable release (`uc_motor_kahin.py` unchanged; Uncertainty results are read as null, as the oracle approximates them) |
| `deneyler/yol_a/a30_ozet.py` | Summary of multi-seed majority-vote results (minimum–maximum rates, signatures of majority-wrong and common-error pairs) |
| `deneyler/yol_a/a30_gecis.py` | Definition-level transitions of the majority verdict when a fourth engine is added |
| `deneyler/yol_a/js_desen_t012.py` | Value-level pattern attribution of `OpT0`–`OpT2` mismatches in the JS engines |
| `deneyler/yol_a/gcql_desen.py` | Pattern classification for google/cql on `OpT0`–`OpT2` and `OpT5` |
| `deneyler/yol_a/blaze_desen.py` | Pattern classification for Blaze on `OpT0`–`OpT5` (`--girdi sabit\|opak`; `--kutuphane` for a subset) |
| `deneyler/yol_a/decimal_temsil.py` | `OpT0b`: Decimal representation (binary floating point) library and its patterns |
| `deneyler/yol_a/girdi_ablasyonu_t5.py` | Input-source ablation on `OpT5`: boundary candidates, solver models, random around candidates, pure random |
| `deneyler/yol_a/girdi_ablasyonu.py` | Input-source ablation on `OpT0`–`OpT4` with each library's own sources, plus pure random inputs in a realistic range and over the full range of each type; every input is labelled with its source (`--pilot`: only the patterns of the main runs) |
| `deneyler/yol_a/aralik_desen.py` | Value-level patterns for the full-range inputs of the ablation (Integer and Decimal overflow, durations beyond the Integer range, binary Decimals, backslash before a quote in string literals) |
| `deneyler/yol_a/girdi_ablasyonu_ozet.py`, `girdi_ablasyonu_tablo.py` | Minimum–maximum over seeds of the pairs found by each source, as JSON or as a LaTeX table |
| `deneyler/yol_a/klinik_senaryo.py`, `klinik_oynat.mjs` | End-to-end scenarios: outputs of published WHO HIV and CDC libraries on synthetic FHIR records in cql-execution, as released and with a listener that stops at an `Error` message |
| `deneyler/yol_a/gcql_cqltests.py`, `blaze_cqltests.py` | Runs `cql-tests` on google/cql and Blaze |
| `deneyler/yol_a/gorunurluk.py` | Visibility of engine divergences in the official suite (input: the output of `cql_tests_uyum.py`; run that first) |
| `deneyler/yol_a/takim_kaymasi.py`, `blaze_kopya.py` | Compares the `cql-tests` copies that engines run in their CI with the current suite |
| `deneyler/yol_a/topluluk_sonuclari.py` | Relevant tests in the engine results published in [`cql-tests-results`](https://github.com/cqframework/cql-tests-results) |
| `deneyler/yol_a/maruziyet.py` | Structural count, in FHIR packages (CDC, WHO), of the ELM constructs that trigger divergences |
| `deneyler/yol_a/d10_who_esik.py`, `d15_gosterim.py` | Effect of two divergences on published libraries |
| `deneyler/yol_a/gcql_derlem.py` | Whether google/cql can parse the published libraries |
| `docker/compose.yaml` | HAPI FHIR `v9.0.0-1` and Blaze `1.14.0` (pinned versions) |
| `docker/smoke/smoke.py`, `ifadeler.json` | Single-expression smoke test on the servers and the local JS engines |

## Running

Commands are run from `smt/`. On Windows, write `.venv/Scripts/python.exe` instead of `.venv/bin/python`. Console output contains non-ASCII text, and `-I` (isolated mode) ignores `PYTHONIOENCODING`, so pass `-X utf8`.

```
# Scalar operators and error semantics
.venv/bin/python -I -X utf8 cevirici/ceviri_dogrulama.py --kutuphane OpT0 OpT1 --motor cqf-js --uyum spec
.venv/bin/python -I -X utf8 cevirici/ceviri_dogrulama.py --kutuphane OpT2 --motor cql-execution --uyum spec
.venv/bin/python -I -X utf8 cevirici/rapor.py

# Lists, queries, interval relations (a few minutes per run)
.venv/bin/python -I -X utf8 cevirici/ceviri_dogrulama_t23.py --motor cqf-js --uyum spec
.venv/bin/python -I -X utf8 cevirici/siniflandir_t23.py cevirici/testler/dogrulama_t23_*.json

# Official test suite
.venv/bin/python -I -X utf8 cevirici/cql_tests_uyum.py --paket <cql-tests>/tests/cql --is 4

# Mutation analysis (about 1 minute) and demonstration
.venv/bin/python -I -X utf8 cevirici/mutasyon.py
.venv/bin/python -I -X utf8 cevirici/ornek_kanit.py

# Counterexample -> FHIR Bundle: round trip and end-to-end replay
.venv/bin/python -I -X utf8 cevirici/fhir_bundle.py --vaka 300 [--bundle-dizini DIR]

# String operations (full run a few minutes per engine; about 30 s with --carpim 60)
.venv/bin/python -I -X utf8 cevirici/ceviri_dogrulama_t4.py --motor cqf-js|cql-execution [--carpim 60] [--sifir-bekle]

# Date operations (full run 5-15 minutes per engine; short run with --carpim 30 --rastgele 50)
.venv/bin/python -I -X utf8 cevirici/ceviri_dogrulama_t5.py --motor cqf-js|cql-execution [--carpim 30] [--sifir-bekle]

# FHIR type abstraction (FHIRHelpers 4.0.1 is downloaded from a pinned commit and checked with SHA-256)
.venv/bin/python -I -X utf8 cevirici/fhir_dogrulama.py [--rastgele 300] [--sifir-bekle]
# Harness sensitivity: deliberate fault M1...M5 (exit code 1 or an exception = fault caught)
.venv/bin/python -I -X utf8 cevirici/fhir_mutant.py M1 [--rastgele 300]

# Semantic coverage (FHIR packages; missing includes with --bagimlilik)
.venv/bin/python -I -X utf8 derlem/anlamsal_kapsam.py --corpus NAME=<package.tgz> [--bagimlilik <package.tgz>] [--json FILE]
```

With `--sifir-bekle` the script exits with code 1 on a mismatch that it cannot explain, an engine error or an unexpected subset classification (used in CI).

Conformance modes (`--uyum`):
- `spec`: ELM nodes follow the ELM logical specification.
- `cqf-js`: a known deviation of the cqf-js engine is also modelled, so that the remaining mismatches can be separated.

The same scripts run on google/cql with `--motor google-cql` (build it first, see `smt/gcql/README.md`). Definitions the engine cannot parse are counted as unsupported, not as mismatches. `ceviri_dogrulama_t4.py` and `siniflandir_t23.py` also recognise the patterns specific to this engine. Pattern classification for `OpT0`–`OpT2` and `OpT5` on this engine is in `deneyler/yol_a/gcql_desen.py`.

## Engine comparison harnesses (`deneyler/yol_a/`)

Commands are run from `smt/`. Z3's in-process state affects the generated vector set; to get identical counts, run each library in a separate process with the same seed. Patterns and the number of unexplained mismatches do not depend on the seed.

```
# Oracle versus majority vote (three lineages; four with --blaze)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/uc_motor_kahin.py --kutuphane OpT1 --tohum 7 --json RESULT.json
BLAZE_GIRDI=opak .venv/bin/python -I -X utf8 ../deneyler/yol_a/uc_motor_kahin.py --kutuphane OpT1 --tohum 7 --blaze http://localhost:8081/fhir --json RESULT.json

# Value-level patterns: JS engines, google/cql, Blaze (for Blaze first: cd docker && docker compose up -d blaze)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/js_desen_t012.py --motor cql-execution --json RESULT.json
.venv/bin/python -I -X utf8 ../deneyler/yol_a/gcql_desen.py --json RESULT.json
.venv/bin/python -I -X utf8 ../deneyler/yol_a/blaze_desen.py --blaze http://localhost:8081/fhir --girdi opak --json RESULT.json

# Majority vote with the beta of cql-execution (first: npm install cql-execution@4.0.0-beta.1 in an empty directory BETA)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/a30_beta.py BETA/node_modules/cql-execution --kutuphane OpT1 --tohum 7 --json RESULT.json

# Fault injection into the core translation (15 faults, two engines), then reclassification
.venv/bin/python -I -X utf8 cevirici/cekirdek_mutant.py hepsi --cikti OUTDIR --tohum 31
.venv/bin/python -I -X utf8 cevirici/cekirdek_mutant.py ozetle --cikti OUTDIR

# Visibility in the official suite (run cevirici/cql_tests_uyum.py first)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/gorunurluk.py

# Input-source ablation on the other libraries (one seed per call; seeds 5 and 11-14 in the article, 41 as a control)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/girdi_ablasyonu.py --kutuphane OpT0 OpT0b OpT1 OpT2 OpT3 OpT4 --tohum 5 --dizin OUTDIR
.venv/bin/python -I -X utf8 ../deneyler/yol_a/girdi_ablasyonu_ozet.py OUTDIR --json SUMMARY.json

# End-to-end scenarios on published libraries (optional --beta BETA/node_modules/cql-execution adds the beta)
.venv/bin/python -I -X utf8 ../deneyler/yol_a/klinik_senaryo.py --pkg PKGDIR --json RESULT.json
```

Scripts that work on published libraries (`maruziyet.py`, `d10_who_esik.py`, `d15_gosterim.py`, `gcql_derlem.py`, `klinik_senaryo.py`) expect the FHIR packages (`fhir.cdc.opioid-cds-r4`, `smart.who.int.immunizations`, `smart.who.int.hiv`) in the directory given with `--pkg`. The packages are not in this repository; download them from their publishers' package servers.

## Smoke test (Docker)

The two servers together need about 8 GB of memory.

```
cd docker
docker compose up -d
python smoke/smoke.py --sunucu blaze=http://localhost:8081/fhir --sunucu hapi=http://localhost:8080/fhir --yerel
docker compose down -v
```

- `--yerel` also adds the two JS engines; `npm ci` must have been run in `smt/cql2elm/`.
- Result marks: ✓ conforms to the specification, ✗ does not conform, ? ambiguous or not comparable.
- If a server has no `$cql` operation (HTTP 404/405/501), the result is `ISLEM_YOK` (no operation).
- If the control expression `K0` (`1 + 1`) does not return 2, that server's results are not interpreted.
- Blaze's `$cql` operation takes a single expression and does not support custom includes, so the test expressions are self-contained.

## Supported subset (summary)

- **Value model:** every value is a (null?, value) pair; logic is Kleene logic.
- **Numbers:** Integer is 32-bit; overflow gives null. Decimal ranges over ±(10²⁸−1)/10⁸.
- **Time and intervals:**
  - DateTime is UTC milliseconds; Date is a day number (proleptic Gregorian calendar). Both have full precision only. Free variables are constrained to the CQL value range (0001–9999). A narrower data-domain assumption for proofs can be given with `zaman_araligi`; otherwise date arithmetic at the edge of the range (e.g. 9999-12-31 + 1 day) yields a counterexample as a run-time error.
  - Calendar arithmetic: adding years and months clamps to the last day of the month; year and month durations follow the definition in CQL Appendix H (the largest n with a + n periods ≤ b); week difference counts Sunday boundaries.
  - `CalculateAgeAt`, `CalculateAge`, `Today`, `DateFrom` and `ToDate` are supported. The evaluation time zone is assumed to be UTC.
  - The specification normalises offsets only at hour precision and below. Therefore DateTime operations that depend on calendar boundaries at day precision or above are outside the subset in the same translation as a DateTime literal with a non-zero offset.
  - Intervals support open and closed boundaries and null boundaries; an invalid interval is a run-time error.
- **Lists and queries:**
  - Lists are symbolic records of at most `k` elements.
  - Single-source queries are supported: `where`, `return`, `exists`, `Count`.
- **Data access:** definitions containing `Retrieve` are abstracted as free lists of `k` elements.
- **FHIR types (FHIR 4.0.1 ModelInfo):** primitive classes map to System types; other classes are records whose fields are expanded on demand; choice types through `As`/`Is`; an absent list field is null. FHIRHelpers primitive conversions are the identity, and `ToCode(Coding)` builds a Code. FHIR `date` and `dateTime` values are assumed to have full precision.
- **Choice types and functions:**
  - `Is` with a target that is not in the choice type is false, `As` is null. A supertype target maps to that choice. A subtype target (depends on the run-time type) and mixed FHIR/System choices are outside the subset.
  - `As` to a choice type converts from the operand's static type.
  - Overloaded functions are resolved with the ELM `FunctionRef.signature`; without a signature the call is outside the subset.
  - `if`/`case` branches with constant conditions are not translated.
  - `Message`: the result is the source; with a true condition and severity `Error` it is a run-time error. Severity, code and message must be constant strings.
- **Strings:**
  - Modelled as sequences of UTF-16 code units (the same unit as the JS and Java engines).
  - Concatenation, `Combine`, `Length`, indexing, `StartsWith`, `EndsWith`, `PositionOf`, `LastPositionOf`, `Substring` and Integer/Boolean `ToString` are modelled exactly.
  - `Upper`, `Lower`, `Matches`, `ReplaceMatches` and `ToString` of other types are uninterpreted functions (over-approximation).
- **Contradictions in the specification:** if two normative texts contradict each other, the reading of the official `cql-tests` is followed; if the suite also contradicts, the text that explicitly defines the boundary is followed. If the text and a test contradict on a value and the definition cannot be translated without that value, the definition is rejected.
- **Outside the subset:**
  - partial-precision time (partial `Date`, `Time`, partial `DateTime`), `ToDateTime(Date)` and week-precision comparison;
  - string equivalence, ordering and `Split`; list algebra;
  - FHIRHelpers conversions such as `ToConcept`, `ToQuantity` and `ToInterval`, and equality of FHIR class values;
  - queries with `sort`, `let`, relationships or `aggregate`.
- **Errors and approximations:**
  - An unknown ELM node raises `AltKumeDisi` (outside the subset).
  - A definition with an unsupported query is abstracted with a warning (`Cevirici.uyarilar`).
  - Rounding of Decimal division to 8 digits is not modelled.
  - Uncertainty at an open null boundary is approximated as null.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
