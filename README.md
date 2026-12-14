# Universally Preferable Behaviour

**[Working paper 0.7](PAPER.md)** · [Short proof](slim/Imposition.lean) · [Examples and objections](checks/ImpositionAudit.lean) · [Verification log](verification.txt)

Bob is asleep. Alice takes his unlocked bicycle against his standing wishes. No one demands that Bob surrender it. Does that save the permission to take it? **No, if the specific initiation that removes his option must be possible for both parties to will together.** This is a conditional reconstruction, not a deduction of that requirement from equal treatment.

[Assumptions](ASSUMPTIONS.md) · [Counterexamples](COUNTEREXAMPLES.md) · [Citation and reuse](RIGHTS.md)

**Reading edition:** Download [docs/index.html](docs/index.html) and open it in a browser. Its links point to the exact source revision. To regenerate after committing the manuscript and proofs, run `python3 render.py` with Pandoc, Beautiful Soup 4 and full Git history. The reader needs no external assets. Building it does not enable GitHub Pages.

## Start here: the unlocked bicycle

Start with [the five duties](PAPER.md#what-the-rules-protect), [the assumptions](PAPER.md#what-we-assume) and [what follows if we reject them](PAPER.md#what-would-we-have-to-accept-instead). For the first proof, read §§1.1–1.4. [Imposition](slim/Imposition.lean) has no project imports. Read `no_share` for the intermediate result, `exclude_of_no_share` for the use of `Test`, and `duty_of_exclusion` for the role of a permitted alternative. `exclude` and `duty` combine these steps. `price` checks the converse. Under these definitions the test is exactly the exclusion of opposed initiated losses. For the quick standalone check use Lean 4.12.0:

```sh
lean -DwarningAsError=true slim/Imposition.lean
```

[ImpositionAudit](checks/ImpositionAudit.lean) tests sleep, asking, physical access, an agreed loan, an unsettled position, opposed killing and optional defense. `same_ride` compares the two rules at eight o’clock. `reciprocal` rejects B under the new premise, while `rival_case` shows why removing the actor’s wish is insufficient. `both` returns duties on the original scenes. [ImpositionChecks](checks/ImpositionChecks.lean) prints all new theorem types and axiom reports. Run the full verifier below to check the applications.

The [five duties](proof/Direct.lean#L79) still use the stronger [valid authorization test](proof/Audit.lean#L27), which includes capacity and information. All 0.6 Lean sources are retained. The classification and enforcement studies below are comparisons, not prerequisites of the short proof.

## In 0.6: the duty behind a demand

Read §6.9 and [Demand](slim/Demand.lean). `independent` separates the prohibition from permission to intervene, `warrant` recovers the exact 0.5 condition, and `price` and `scope_price` check the converse. [DemandAudit](checks/DemandAudit.lean) applies the argument to the bicycle and tests the rival and defense. The demand itself, not just the intervention rule, must be subject to the requirement. No 0.5 Lean source changed. Use the full run below.

## In 0.5: what does permission to enforce presuppose?

Read §§6.7–6.8 of the paper. [Enforcement](slim/Enforcement.lean) tests support for a rule, joint authorization of its exercise, and authority to stop another person’s conduct separately. [EnforcementAudit](checks/EnforcementAudit.lean) rechecks the original domain and compares four rules for the bicycle. [EnforcementChecks](checks/EnforcementChecks.lean) lists all 20 new results. Use the full verifier. No existing Lean module changed.

## Section 6: the book’s argument by elimination

[Book](slim/Book.lean) reconstructs the lighter, the island, the property argument and the seven categories. `theft_and_murder` uses the feasibility and imposition restrictions in `Classification`, not `Covers`. `five_by_elimination` gives a separate extension to the original five, using shared authorization to test a positive command. See [BookAudit](checks/BookAudit.lean) for open access, the reverse implication, premise tests and positive controls. [BookChecks](checks/BookChecks.lean) prints all 17 new signatures and axiom reports. Run the full checker, not `--core`, for this argument.

## Start here for the consent argument: one standalone file

[Prohibitions.lean](slim/Prohibitions.lean) imports no project modules. With Lean 4.12.0, run:

```sh
lean -DwarningAsError=true slim/Prohibitions.lean
```

Read `Evidence`, then the three theorems `invalid`, `exclude` and `prohibitions`. The first tests consent; the second rules out permission; the third shows refraining is the only permitted plan. No ranking, enforcement or experiment is imported. Each application requires an initiation and the indicated decision facts. See section 3 of the paper for the extended list.

[SlimAudit](checks/SlimAudit.lean) tests every kind, the strength of the premises, and what happens if one is dropped. [Replay](checks/Replay.lean) recovers the five original duties on the original cases and covers the archived lists of intrusions, interference with peaceful choices and interference with defenses. The lists transfer, not the old argument for classifying each case. These files import the short proof, never the reverse.

## Working modules: the original five, ranking and counterexamples

1. [Frame](proof/Frame.lean) defines the two roles, consent, the five descriptions and the abstract rule test. Property standing and the capacity restriction are inputs.
2. [Direct](proof/Direct.lean) proves `blocked`, `exclude` and `five`. Stop at `five` for the short argument. Continue to `result` for a complete verdict rule under a specified ranking.
3. [Audit](proof/Audit.lean) checks the strength of the premise (`cost`), the bicycle, agreement and defense (`controls`), and an impartial rival (`rival`, `changed_ranking`).
4. [SCheck](proof/SCheck.lean) prints the 27 core statements and axiom reports. It is a test driver, not an input to `Direct`.

## Reproduce from the repository root

Use Python 3.9+ and Lean 4.12.0. With the `elan` toolchain manager installed, run `elan toolchain install leanprover/lean4:v4.12.0`. Otherwise put Lean 4.12.0 on your PATH or set `LEAN` to the absolute path to its executable. No mathlib or third-party Python packages are needed. The checker works offline after installation.

```sh
python3 verify.py --core
python3 verify.py --log replay.txt
diff -u verification.txt replay.txt
```

For compatibility, `--core` checks the four original working files. The full run checks **63 Lean files and 347 axiom reports**: 27 original checks, 230 experimental checks, 17 in [PublicationChecks](checks/PublicationChecks.lean), 17 in [BookChecks](checks/BookChecks.lean), 20 in [EnforcementChecks](checks/EnforcementChecks.lean), 16 in [DemandChecks](checks/DemandChecks.lean) and 20 in [ImpositionChecks](checks/ImpositionChecks.lean). It compiles two archived sources for the comparison. The final command compares your log to the recorded run. Counts refer to audit commands, not independent discoveries. An empty list of logical axioms does not erase theorem hypotheses.

The checker matches the source bytes to [the manifest](sources.sha256), builds in a fresh temporary directory, treats warnings as errors and checks the audit output. For a modified research fork, review the diff and regenerate the manifest intentionally; a source mismatch is not a Lean proof failure.

## Further tests and earlier work

The core does not import the experiments. They use their own definitions. Read [Pursuit](experiments/Pursuit.lean) for the distinction between invitation and compulsion, [Refusal](experiments/Refusal.lean) for optional resistance, and [Verdict](experiments/Verdict.lean) for the link to the original [switch counterexample](experiments/Switch.lean). [SharedTests](experiments/SharedTests.lean) explores an alternative argument from moral agreement. These are tests of proposed inferences, not additional hypotheses of `Direct.five`.

[Version 0.1](archive/0.1/README.md) preserves the earlier independent-grounds argument and its [exchange appendix](archive/0.1/Appendix.lean). Its premise numbers do not apply to the present proof. To audit its original test drivers separately, run `(cd archive/0.1 && sh verify.sh)`.

For review, name the definition or theorem you would change, give a case that distinguishes the two versions, and specify which permission changes. The publication question is whether the stronger premise can be defended from more basic commitments of UPB.
