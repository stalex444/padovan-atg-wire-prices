# Local checks of the six declarations

25 December 2026

The solution modules and the Mathlib-only challenge built on Lean 4.35.0-rc2 with Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. The build used a local cache of the pinned dependencies. [Build log](build.txt) shows six warnings, all for the intentional Challenge placeholders. [Axiom output](axioms.txt) gives the dependencies of the solution theorems.

The bundled Lean exporter produced separate exports for the Challenge and Solution modules with all six target names, built-ins, primitive declarations and permitted axioms. Lake Comparator matched the statements and checked the exported solution with Lean paranoid, lean4lean, NanoDa, con-leche, con-ron and the default Lean kernel. See [the local log](comparison.txt).

The host was macOS. This local check used the two prepared exports without the Linux sandbox. The warning in the log records that limitation. It is a consistency check on this build. The registry must build from source in its own environment. No registry result, rendering or editorial decision is implied.

[The source checks](preflight.txt) concern the local snapshot and its metadata. They do not establish priority, research interest or the correctness of the interpretation of a preprint.

Policy snapshot [248e2df9](https://github.com/PalomarRegistry/PalomarPolicy/tree/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f). The manual workflow uses [submission pipeline e6254aed](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8). The local source checks include validation against the formalization.yaml v0.4 schema.
