# Open Mathematical Exchange Format (`xilon-omxf/v1`)

`xilon-omxf/v1` is a standalone, language-independent JSON interchange schema designed to serialize, verify, resume, and exchange mathematical research artifacts without assuming the presence or structure of any external repository.

## Top-Level Structure

Every `xilon-omxf/v1` document contains:
- `format`: `"xilon-omxf/v1"`
- `schemaUri`: `"urn:xilonai:omxf:v1"`
- `standalone`: `true`
- `integritySha256`: canonical sorted-key SHA-256 digest of all payload collections
- `theorems`: array of verified or open theorem DAG nodes (`id`, `kind`, `statement`, `domain`, `axiomsUsed`, `minimalHypotheses`, `verifiedBy`, `verified`)
- `theoremDependencyEdges`: directed dependency edges (`PROVES | REQUIRES_HYPOTHESIS | REFUTES | GENERALIZES`)
- `lemmas`: reusable verified intermediate lemmas
- `conjectures`: open, verified-finite, constructive, or counterexample-refuted conjectures
- `graphs`: canonical vertex-edge graph descriptors (`graph_<hash16>`)
- `certificates`: SAT models, RUP, DRAT, LRAT, Farkas $\mathbb{Q}$, $\mathbb{F}_2$ Gaussian, PC, Addition-Chain, and Lean 4 certificates
- `partialProofs`: resumable subgoal decompositions (`completedSubgoals`, `openSubgoals`, `progressInvariant`)
- `searchTrees`: incremental SAT / branch-and-bound proof trees (`IncrementalProofTree`)
- `counterexamples`: falsifying witnesses with independent verifier tags
- `algorithms`: declarative solver / discovery algorithm descriptors
- `checkpoints`: autonomous research laboratory state snapshots for exact continuation after interruption
