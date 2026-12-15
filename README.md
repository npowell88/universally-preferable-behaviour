# A Formal Proof of Universal Preferable Behavior

**[Read the paper](PAPER.md)** · [Verify the results](#verify-the-results) · [Recorded results](verification.txt) · [Citation and reuse](RIGHTS.md)

This working paper (version 0.7) reconstructs part of Stefan Molyneux’s argument for secular ethics. The paper gives the proofs in English. Lean 4 checks what follows from the stated assumptions.

## Table of contents

- [Why seek a proof of secular ethics?](PAPER.md#why-seek-a-proof-of-secular-ethics) · [What the rules protect](PAPER.md#what-the-rules-protect) · [Why formalize the argument?](PAPER.md#why-formalize-a-moral-argument)
- [Logical foundations](PAPER.md#logical-foundations) · [Definitions and scope](PAPER.md#definitions-and-scope) · [Structural requirements](PAPER.md#structural-requirements) · [Moral premises](PAPER.md#moral-premises)
- [Which premises does each proof use?](PAPER.md#which-premises-does-each-proof-use) · [Where could we disagree?](PAPER.md#where-could-we-disagree)

1. [The difference between asking and imposing](PAPER.md#1-the-difference-between-asking-and-imposing)
2. [A rule that treats everyone alike](PAPER.md#2-a-rule-that-treats-everyone-alike)
3. [What the five descriptions mean](PAPER.md#3-what-the-five-descriptions-mean)
4. [The proof and the price of its premise](PAPER.md#4-the-proof-and-the-price-of-its-premise)
5. [What preferability adds](PAPER.md#5-what-preferability-adds)
6. [Can everyone be permitted to steal?](PAPER.md#6-can-everyone-be-permitted-to-steal)
7. [Conclusion](PAPER.md#7-conclusion)

[Reproduction notes](PAPER.md#reproduction) · [Sources](PAPER.md#sources) · [Assumption index](ASSUMPTIONS.md) · [Counterexamples](COUNTEREXAMPLES.md)

**Offline reading:** Download [the standalone HTML edition](docs/index.html) and open it in a browser. Its proof links point to the source revision used to build it.

## Verify the results

### 1. Get the code and Lean

Use Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan), the Lean toolchain manager. In a terminal on Linux, macOS or WSL, run:

```sh
git clone https://github.com/npowell88/universally-preferable-behaviour.git
cd universally-preferable-behaviour
elan toolchain install leanprover/lean4:v4.12.0
lean --version
```

Check that Lean reports **4.12.0**, the version in [lean-toolchain](lean-toolchain). If that version is already on your `PATH`, skip the elan installation step. No mathlib or third-party Python packages are needed to verify the proofs.

### 2. Rebuild and compare

From the repository root, run:

```sh
python3 verify.py --log replay.txt && diff -u verification.txt replay.txt
```

The [verifier](verify.py) checks the Lean files against [their recorded hashes](sources.sha256), builds them in a fresh temporary directory with warnings treated as errors and checks the axiom reports. Look for:

```text
PASS: 63 Lean files; 353 axiom checks; no axiom dependencies.
```

If `diff` prints nothing and exits successfully, your report matches [the recorded run](verification.txt). If you see `Source mismatch`, check for local edits or line-ending changes before retrying. The verifier stopped before checking the proofs.

### 3. Inspect a result

Search `replay.txt` for `Imposition.no_share_iff`. Its statement mentions no moral rule. Then compare `Imposition.exclude_of_no_share` (adds `Test` and scope) with `Imposition.duty_of_exclusion` (needs a permitted choice). For the five descriptions, follow `Direct.blocked_joint` → `Direct.exclude_target` → `Direct.five`.

Compare `Imposition.price` with [the proof](slim/Imposition.lean) and §1.3 of the paper. The `↔` means the implication goes both ways: the test is exactly as strong as excluding the acts defined as `Opposed`. **“No axiom dependencies” does not mean “no assumptions.”** Lean checks the deduction; readers can still dispute the premises or the interpretation of Molyneux’s argument.

## Proofs and examples

| Question | Lean proof | Cases and checks |
| --- | --- | --- |
| Can both people will this act? | [Imposition](slim/Imposition.lean) | [Bicycle and rival rules](checks/ImpositionAudit.lean) · [Statements](checks/ImpositionChecks.lean) |
| What counts as valid consent? | [Prohibitions](slim/Prohibitions.lean) | [Cases](checks/SlimAudit.lean) · [Replay](checks/Replay.lean) |
| How do the five duties and ranking follow? | [Definitions](proof/Frame.lean) · [Direct](proof/Direct.lean) | [Rival ranking](proof/Audit.lean) · [Statements](proof/SCheck.lean) |
| Can we rule out theft by elimination? | [Book](slim/Book.lean) | [Cases](checks/BookAudit.lean) · [Statements](checks/BookChecks.lean) |
| Who may enforce a rule? | [Enforcement](slim/Enforcement.lean) | [Four rules](checks/EnforcementAudit.lean) · [Statements](checks/EnforcementChecks.lean) |
| Can a duty stand without enforcement? | [Demand](slim/Demand.lean) | [Cases](checks/DemandAudit.lean) · [Statements](checks/DemandChecks.lean) |

**Other checks:** `lean -DwarningAsError=true slim/Imposition.lean` checks the standalone bicycle proof. `python3 verify.py --core` checks only the four original files in `proof/`. Neither replaces the full run, which includes the [experiments](experiments/) and two archived sources. To repeat the separate [version 0.1](archive/0.1/README.md) checks from [GitHub Actions](.github/workflows/verify.yml), run `sh archive/0.1/verify.sh`.

**Rebuild the reader:** With full Git history, Pandoc and Beautiful Soup 4 installed, run `python3 render.py` after committing the paper and proofs.
