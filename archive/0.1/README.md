# Universally Preferable Behaviour

**[Read the working paper](PAPER.md)** · [Core proof](UPBPaper.lean) · [Extended results](Appendix.lean) · [Verification output](verification.txt)

Alice wants to borrow a bicycle Bob made. Bob refuses. If taking it would save resources, can an impartial rule still allow her to take it? This reconstruction of Stefan Molyneux’s UPB shows where that question turns on a judgment about justification. The paper explains the argument in plain English, compares it with Morgan Thomas’s jurisdiction approach, and links each result to its proof.

## What is proved?

- **Five cases.** Under a non-imposition premise (A6) and an absence-of-grounds premise (A10), no permitted instance exists for the specified cases of murder, rape, child sexual abuse, assault or theft. The property case is limited to a sole maker’s retained use. [Test each premise separately.](Check.lean)
- **A complete rule.** Given a test of grounds, the proposed rule passes the formal UPB test relative to its associated comparison. The test alone does not select which grounds are morally adequate.
- **Exchange and defense.** The optional appendix proves a general test for necessary bans and applies it to another model. It distinguishes protection against interference from permission to act. [Inspect its hypotheses.](CheckAppendix.lean)

## Run the proofs

Use Lean 4.12.0 and Lake. The [toolchain file](lean-toolchain) pins the version. No Mathlib or other external Lean packages are required. From the repository root:

```sh
lean -DwarningAsError=true UPBPaper.lean
lake build
lake env lean -DwarningAsError=true Appendix.lean
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true CheckAppendix.lean
```

The first command checks the standalone argument. The last two print the theorem signatures and axiom reports. To reproduce the recorded audit in one command, run `sh verify.sh`. The script fails on a build error, a warning in the checked files, or an unexpected axiom report. Compare its output with [verification.txt](verification.txt).

An empty axiom report does **not** erase the hypotheses in the theorem statement. For a useful first review, compare `UPBPaper.five`, `UPBPaper.upb` and `Audit.dropA10`. Which premise or factual classification would you change, and what verdict would change with it?
