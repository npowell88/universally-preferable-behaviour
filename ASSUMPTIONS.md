# What does the proof assume?

Suppose Alice takes Bob’s bicycle while he sleeps. Which part of the argument changes if it was a loan? Which part changes if we know nothing about Bob’s wishes? These questions separate three things the proof needs: who has standing, what that person wants, and what weight a rule gives their answer.

The paper starts with [consistency](PAPER.md#consistency) and [definitions and scope](PAPER.md#definitions-and-scope). It then asks two kinds of questions:

- **How does the standard work?** [Uniformity](PAPER.md#uniformity-treating-like-cases-alike) requires like cases to receive like verdicts. [A way to comply](PAPER.md#a-way-to-comply) requires at least one permitted plan in each case.
- **Whose decision matters, and how?** [Standing](PAPER.md#standing-who-has-a-say) tells us whose answer to consider. The [joint willingness test](PAPER.md#the-joint-willingness-test) and the [authorization test](PAPER.md#the-authorization-test) give different conditions for permission. Each proof uses one of them.

The [concert examples](PAPER.md#where-could-we-disagree) illustrate the different kinds of disagreement.

The [Lean counterexamples](checks/ImpositionAudit.lean#L190-L208) separate the requirements. `structure_without_bridges` supplies one uniform, live rule that fails both permission tests on the bicycle case. `exclusion_without_duty` supplies a uniform rule that satisfies both tests but permits neither plan. The second rule shows why ruling out the ride alone doesn’t establish a duty to refrain.

## The short argument · paper §1

1. **Standing sets the scope.** Bob has a say over the use of his bicycle. The example takes his title as given. Similarly, a person has standing concerning their own body. The model neither allocates ownership nor requires that no one else have standing.
2. **The loss is a comparison.** Fix the same time in two histories. Bob can still use the bicycle if Alice refrains, but cannot if she takes it. Merely asking leaves that option intact. The case classifies the taking as initiated, not defensive.
3. **Opposition is a fact about this act.** Bob wants the bicycle left there. Neither sleep nor a missing lock supplies his answer. In the model, an unsettled answer can be completed with a yes, but a settled no cannot. `no_share` proves that joint willing is impossible while that no stands. It has no permission premise or conclusion.
4. **The joint willingness test (`Test`) is the moral premise.** For a permitted initiation causing such a loss, both roles must be able to will that same act together with the affected person’s settled position fixed. The argument from equal standing in §1.2 gives a reason for adopting this test. Applying a rule equally to everyone does not by itself establish it. `exclude_of_no_share` applies this premise to an initiation causing a loss. The `same_ride` check holds the refusal fixed and shows what changes under a rival rule.
5. **At least one choice must be permitted to establish a duty.** `exclude` already rules out the taking. `duty` adds this existence premise to show that refraining is permitted and is the only permitted choice on the two-option menu.

See [the complete short proof](slim/Imposition.lean) and [its applications](checks/ImpositionAudit.lean). `price` proves the converse too: on this domain the test is equivalent to excluding every opposed initiated loss. This is where opposition becomes decisive. It is not part of the definition of standing.

## When opposition is unknown · paper §§3–4

The five duties use [a stronger test](proof/Direct.lean). `blocked_joint` rules out joint authorization from the descriptions and the conditions on valid decisions alone. `exclude_target` applies the authorization test (`Covers`) to rule out permission. `five` requires a way to comply (`Live`) to establish the duties. Neither uniformity nor the joint willingness test is an additional hypothesis of `five`. The [authorization audit](proof/Audit.lean) explains how assent, freedom, information and capacity enter. The short argument alone cannot rule out every case of missing consent.

The [counterexamples](COUNTEREXAMPLES.md) compare these commitments. The [Lean report](verification.txt) checks deductions from the stated inputs. It does not certify those inputs as moral truths.
