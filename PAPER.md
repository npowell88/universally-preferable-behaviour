# A Formal Proof of Universal Preferable Behavior<a id="universally-preferable-behaviour-the-unlocked-bicycle"></a>

**npowell88 · Working paper 0.7 · A reconstruction in Lean 4**

## Abstract

Suppose a country votes to abolish slavery. Overnight, owning another person becomes illegal. **What made it wrong the day before the vote?**

Stefan Molyneux wrote *Universally Preferable Behaviour: A Rational Proof of Secular Ethics* to find a way of answering questions like this by reason, without appealing to the authority of God or the state. He wanted a way to test a moral theory as openly as a scientist tests a theory about the natural world.[1]

This paper reconstructs part of his argument. If Bob objects to Alice riding his bicycle, they cannot both be willing for her to take that ride while his objection stands. Does that mean Alice may not take his bicycle? We use Lean 4 to separate what follows from the definitions from what follows only after we adopt a rule about permission. Under a stronger requirement of valid authorization and a requirement that people have a way to comply, we prove five duties in the cases specified below: **do not murder, rape, sexually abuse a child, assault or steal.**

## Why seek a proof of secular ethics?

Imagine trying to make the case for abolition **before** the vote. “It’s against the law” is false. “Most people here oppose it” might be false too. “I wouldn’t want to be a slave” tells us something important about you. How do you get from there to a duty that binds the person who wants to own you?

This is the ambition behind **Universally Preferable Behaviour (UPB)**. In a moral argument, Molyneux uses “universally preferable” to mean “objectively required.” He is asking what each of us ought to do even when we would rather do the opposite.[1]

For Molyneux, the stakes range from how we raise children to how nations justify war. He worries that we teach children to accept our customs as moral truths long before they can question them. And he asks why putting on a uniform can turn an act we would otherwise condemn into one we praise.[1]

**A proof would give the person being told to obey a way to check the rule.** A child who understands why she mustn’t hit her brother can ask, “Doesn’t that reason also apply when you hit me?” Citizens asked to support a war can ask which facts justify the use of force and whether those same facts would justify it if the countries traded places.

A secular proof could travel across borders and generations. People of different faiths, or of none, could examine each step without first agreeing about God. They could pass on the reasoning along with the conclusion, so their children could check it, correct it and apply it to cases their parents never imagined.

That would give us a way to tell moral progress from a change in fashion. If we could show why no one may own another person, we could explain why even a lone dissenter was right before the vote. We could also turn the same test on practices our own generation takes for granted.

To test the method, start with a much smaller question. What distinguishes a gift from a theft? Consider Molyneux’s example in *Essential Philosophy*. If I put five dollars in your hand because I want you to have it, I cannot then accuse you of stealing it.[5] My agreement changes what you may do. What difference does my refusal make?

## What the rules protect

Imagine telling a neighbor, “Please leave my bicycle where it is. I need it tonight.” You leave it unlocked and go to sleep. When you wake up, the bicycle is gone. Your neighbor offers a defense:

> I followed a rule I’d accept for myself. Anyone may use any unlocked bicycle, including mine.

What would you say? Your neighbor has already agreed to trade places. If you still think the taking was wrong, what more do you want a moral rule to respect?

The answer proposed here is that **your refusal must count in the very encounter in which someone proposes to override it**. You can have a say in what happens to your bicycle without having to win a race to the rack. And if you have a say about your bicycle, consider what is at stake when the decision concerns your body.

The five rules have precise meanings in this paper. They concern interventions someone initiates, as distinct from a qualifying defense or an emergency.

- **Murder:** do not carry out a premeditated killing without the person’s valid consent.
- **Rape:** do not initiate sexual contact without the other person’s valid consent.
- **Child sexual abuse:** an adult must not initiate sexual contact with a child. A child lacks the capacity to authorize that contact, whatever the appearance of assent.
- **Assault:** do not initiate bodily force against someone without valid consent.
- **Theft:** do not take another person’s property without valid consent in the circumstances studied here. The bicycle belongs to its maker, who has kept it for use and given no one else a competing claim.

The same reasoning reaches forced labour, coercion, deceptive taking and certain efforts to stop peaceful choices (§3). There is a difference between declining to buy your bicycle and preventing two willing people from completing the sale. The argument against interference gives you no duty to sell.

What makes these rules *preferable*? In the version of UPB we test in §5, refraining ranks above proceeding whenever an initiated act lacks valid authorization. We prove that a rule using this priority can prohibit all five acts while still letting an owner choose whether to lend a bicycle. Why give that priority to authorization? That is the moral question behind the proof.

## Why formalize a moral argument?

Suppose we show that the command **“Everyone must steal”** is impossible to follow. Have we proved **“No one may steal”**? The neighbor has a ready answer: “I never said I had to take it. I said I could.” An argument against a command can leave a permission untouched.

A formal proof makes us write down the difference. Lean 4, a computer program that checks deductions, lets us ask whether a rule can treat like cases alike, leave everyone a way to comply and still permit the ride. It can. In §2 we give such a rule and let readers check it for themselves. That result tells us where an argument for the prohibition needs more work.

We can also run the argument backwards. Does a proposed principle explain a prohibition using a weaker idea, or does it say just as much as the prohibition in different words? For the bicycle argument, the requirement that both parties could will the act turns out to be exactly as strong as a ban on imposing the specified losses over settled opposition (§1.3). A reader who doubts the principle now knows exactly what to challenge. Checking a deduction cannot decide whether to accept its starting point.

## Logical foundations<a id="what-we-assume"></a>

Alice wants to ride Bob’s bicycle tonight. The bicycle is unlocked and ready to ride. Bob has asked her to leave it where it is. You can already answer two questions: *Is Alice physically able to ride away?* Yes. *Does Bob want her to take it?* No. The question for the proof is a third one: **May Alice take it?**

A *case* tells us what Alice proposes and the circumstances. A *plan* is one of the choices we’re considering. Here there are two: ride away on the bicycle or refrain from taking that ride. A *standard* tells us which plans are morally permissible. We can keep the case exactly the same and try out different standards.

Suppose we agree about everything Bob said but disagree about whether Alice may ride. Do we disagree about who has a say, or about what a refusal means for Alice’s choice? To tell the difference, we’ll separate the logic and definitions from the requirements we place on a moral standard.

### Consistency<a id="a1-consistency"></a>

**A statement and its negation cannot both be true in the same respect in the same case.**

Suppose a rulebook says, “Alice may ride tonight.” Compare two possible entries on the next page:

- “Alice is forbidden to ride tonight.” This contradicts the first entry. One says yes and the other says no to **the same question**.
- “Alice may leave the bicycle where it is tonight.” This answers **a different question**. A standard can allow Alice to choose either plan, even though she can’t carry out both.

Why can’t a standard [honor both the permission and the prohibition](proof/Frame.lean#L77-L88)? To honor the permission, it must allow at least one plan in which Alice rides. To honor the prohibition, it must rule out every such plan. No standard can do both. If the second page is blank, it adds neither a permission nor a prohibition.

## Definitions and scope

### Whose answer do we record?

*Standing* means having a say about the option under discussion. It tells us [whose position to record](slim/Imposition.lean#L1-L13) for the person affected by the act. Imagine Bob and Carol standing beside the bicycle. Both have opinions about the ride. Defining *standing* hasn’t told us which person has it. We’ll return to [who has a say](#standing-who-has-a-say) when we state the moral premises.

### Initiation, defense and emergency<a id="a6-initiation-defense-and-emergency"></a>

**Each case specifies whether the act starts an intervention, qualifies as a defense or occurs in an emergency.**

We supply the [classification](proof/Frame.lean#L12-L21) for **each act**, even when several acts belong to one encounter. Consider two questions:

- May Alice ride away with Bob’s bicycle?
- May Bob stop Alice from taking it?

Alice would start the intervention by taking the bicycle. If Bob’s response qualifies as a defense, we record it as such. We need reasons for that classification: calling something a defense doesn’t make it one. The two tests of permission below concern initiations. They leave the permissibility of a qualifying defense or emergency open.

### When does someone lose an option?

[`Scope`](slim/Imposition.lean#L15-L18) asks whether Alice starts the intervention and whether it costs Bob an option he has a say over. To see what counts as losing an option, compare the same moment in two versions of the evening:

- Alice leaves the bicycle where it is. At 8:05 Bob can use it.
- Alice rides away at eight. At 8:05 the bicycle is gone and Bob can’t use it.

We don’t need to know whether Bob planned to go for a ride at 8:05. What changed is whether he *could*. If Alice merely asks to borrow the bicycle and leaves it there, it’s available either way. That request falls outside this test.

### Could both people will this act?

To *will* the act here means to be willing for it to happen. Put the same question to both people:

> Are you willing for Alice to ride away on Bob’s bicycle at eight tonight?

Bob might be quite willing for *someone* to use the bicycle tonight. He might even be willing for Alice to use it tomorrow. Neither answer settles the question about Alice’s ride at eight.

In this two-person reconstruction, an act is **jointly willable** if both people could simultaneously be willing for that very act to happen, keeping the affected person’s settled answer fixed. This is one way to make the idea of possible agreement across all the roles precise. Whether that makes anything *objectively required*, in Molyneux’s sense, is a separate question.

[`Share`](slim/Imposition.lean#L19-L24) asks whether we can give Alice and Bob a pair of answers that fit the case and are both yes. We may put down yes for Alice, the prospective rider. Bob’s position is a fact we supply. For Bob we must keep any answer he has settled on, whether or not he has spoken.

- **In favour:** Bob has settled on yes. Keep his yes and we have two yeses.
- **Undecided:** Bob hasn’t settled on either answer. A yes still fits the case, so two yeses are possible. Bob hasn’t actually agreed.
- **Opposed:** Bob has settled on no. We have to keep it. To get two yeses we’d have to change the case.

**A deduction from the definition.** The last case is the only one in which joint willingness is impossible. We can check that claim in [both directions](slim/Imposition.lean#L26-L46) before we even choose a moral standard. If Bob has settled on no, Alice’s ride fails this test. We still haven’t answered “May she ride?”

### What counts as valid authorization?

Bob might say yes because he thinks Alice means tomorrow. We need a way to distinguish saying yes from authorizing tonight’s ride.

A [valid decision](proof/Frame.lean#L23-L30) requires a yes to each of four questions:

1. **Assent:** Did Bob agree to this ride?
2. **Freedom:** Was he free to refuse?
3. **Information:** Did he have the relevant information when he decided?
4. **Capacity:** Was he able to understand and make this decision?

All four together suffice for validity in this model. One missing yes is enough for the decision to fall short. For example, if Bob agreed but wasn’t free to refuse, we can acknowledge that he said yes to the ride while answering no to the second question.

**What can we vary?** We need one way for both people to meet all four conditions for the same ride. [Only the prospective actor’s decision may vary](proof/Direct.lean#L9-L15). We can give Alice four yeses. We must keep all four of Bob’s actual answers. Even if he could decide differently tomorrow, that wouldn’t change his decision tonight.

Lean calls this possibility [`Joint`](proof/Direct.lean#L13-L15). If Bob’s actual decision is invalid, no pair of valid decisions can include it. If it’s valid, keep it and give Alice four yeses. So in this model joint authorization is possible [exactly when Bob’s decision is valid](proof/Direct.lean#L22-L32). This result, too, says nothing yet about permission.

## Structural requirements

We can ask two questions about a standard even before we know how it treats Bob’s refusal. Does it treat like cases alike? Does it give people a way to comply?

### Uniformity: treating like cases alike<a id="a2-universality"></a>

**For any two cases with the same relevant facts, a plan is permitted in one if and only if the corresponding plan is permitted in the other.**

This is the sense of *universality* we use when we call a standard *uniform*. We have two further choices to defend: which facts count as relevant, and why a moral standard should be uniform in those facts.

Lean calls this [uniformity](proof/Frame.lean#L90-L91). Imagine two descriptions of a proposed ride. In the first, Alice wants to ride Bob’s bicycle and Bob has refused. In the second, Bob wants to ride Alice’s bicycle and Alice has refused. The names have changed places, but in both cases the person proposing the ride faces the same answer from the owner.

Which [facts must match](proof/Frame.lean#L132-L139) for uniformity to require the same verdict?

- **The act:** what someone proposes to do, in what circumstances, and any conditions the description puts on the parties or on consent.
- **Each person’s decision, by role:** compare rider with rider and owner with owner. For each, keep the same answers about agreement, freedom, information and capacity.
- **Two further facts:** whether the act saves resources and whether it stops a current attack.

The model records names, group labels, a wish and an allegation separately. **A uniform standard** cannot change its verdict on the strength of those differences alone. Changing the owner’s answer from no to yes is different: uniformity now allows the verdicts to differ, but doesn’t require them to.

Compare riding with riding, then refraining with refraining. A standard that permits the ride in both otherwise identical cases gives a uniform answer about riding. So does one that forbids it in both. **Uniformity tells us when the answers must match. It doesn’t tell us which answer to give.**

### A way to comply<a id="a4-a-way-to-comply"></a>

**In every case, the standard must permit at least one plan.**

Lean calls this [`Live`](proof/Frame.lean#L93). Imagine a standard that says, “Alice mustn’t ride away.” You might expect that leaving the bicycle alone is allowed. But what if the standard also rules that out?

A standard can be consistent and still leave Alice no way to comply. Forbidding both plans gives the same answer, “no,” to two different questions. That’s different from saying both yes and no to the same question.

The standard can leave Alice a way to comply by permitting one plan or both. To see how this requirement helps establish a duty, suppose we’ve already proved that the standard cannot permit the ride:

1. At least one plan must be permitted.
2. Riding is ruled out, and there’s no third plan.
3. Refraining is permitted and is the only permitted plan.

That last line is what the proof means by a *duty to refrain*.

## Moral premises

### Standing: who has a say?<a id="a5-standing"></a>

**We take the affected person to have a say about their own body and their legitimately held property.**

Suppose Bob owns the bicycle and Carol would like Alice to ride it. Why record Bob’s answer? **The case tells us who owns the bicycle. The standing premise says why that person has a say.** Change just the ownership to Carol and we record her answer instead. If the title is disputed, we have to settle it before we can use the example. Lean starts with the affected person already selected.

Bob needn’t be the only person with a say. He can offer Alice the bicycle and she can decline. So far we have said whose answer matters, without saying what a standard must do when that person refuses.

### The joint willingness test<a id="a3-when-must-joint-willingness-be-possible"></a><a id="a3-could-both-people-will-this-very-act"></a>

**Suppose someone initiates an act that removes an option from a person who has a say over it. If the standard permits that act, it must be possible for both people to will that very act together, without changing the affected person’s position if they’ve already made up their mind.**

Here is the [Lean premise, `Test`](slim/Imposition.lean#L51-L52):

> `∀ x, Scope (f x) → p x true → Share (f x)`

Read `∀ x` as “for every case.” The expression `f x` gives the facts of that case. The arrows mean that **if** the first two conditions hold, **then** the third must hold. Try the test on a rule that lets Alice choose whether to ride.

**1. Does the act fall within the test?** Yes. Alice initiates the ride and Bob loses the option of using the bicycle at 8:05. Together those facts satisfy `Scope`.

**2. Does the standard permit the ride?** Yes. Our proposed rule permits both choices. In Lean, `p x true` says the standard permits Alice to perform the act. The other permission, `p x false`, says she may refrain. Only the first triggers the next question.

**3. Could both answers be yes?** `Share` asks about the very ride the rule permits. Bob’s settled no makes that impossible. So this rule fails the joint willingness test. Permission to leave the bicycle alone doesn’t rescue its permission to ride.

**Where did the moral judgment enter?** We defined what it means for Alice and Bob to be able to will the same act. The joint willingness test adds that a standard may permit an act in scope only if both people could will it. A critic can accept the definition, agree that the ride fails it, and still think Alice may ride. Conversely, even if Bob is willing, the test doesn’t require the standard to permit the ride. Section 1.3 [checks how strong this premise is](slim/Imposition.lean#L79-L83).

### The authorization test<a id="a7-when-does-permission-require-valid-authorization"></a><a id="a7-could-both-people-validly-authorize-this-act"></a>

**For every initiated intervention, if the standard permits it, there must be at least one way for both parties to validly authorize that very intervention while preserving the affected person’s actual decision.**

Lean calls this [`Covers`](proof/Direct.lean#L55-L58). The authorization test applies to every initiated intervention, whether or not we’ve shown a loss of an option. It also asks more of the affected person’s decision.

The definition of a valid decision tells us how to check Bob’s answer. The authorization test tells us when the absence of a valid decision rules out permission.

**When do the two tests give different answers?** Go back to the version of the case where Bob is undecided. At eight he says, “I haven’t decided yet.” He’s free to refuse, has the relevant information and has capacity. Consider a standard that permits Alice to take the bicycle now, removing Bob’s option to use it.

- **Joint willingness:** Could Bob be willing without reversing a settled answer? Yes. He hasn’t settled on an answer, so this test leaves permission open.
- **Authorization:** Has Bob actually agreed, freely, with the relevant information and capacity? No. He hasn’t agreed, so this test rules out permission.

Now suppose that at eight Bob instead agrees freely, with the relevant information and capacity. His decision in that version of the case is valid. Even then, the authorization test doesn’t require the standard to permit the ride. It tells us what must be true *if* the standard permits it.

### Which premises does each proof use?

- **The opposed act (§1).** We supply the person with standing, the initiation, the loss of an option and the settled refusal. The [joint willingness test](#the-joint-willingness-test) rules out permission without appealing to authorization. The lost option is use of the bicycle in one case and continued life in the case of an opposed premeditated killing.
- **The five descriptions (§4).** The descriptions and the conditions on valid decisions rule out joint authorization. The [authorization test](#the-authorization-test) rules out permission. We don’t need the joint willingness test or a separate finding of settled opposition.
- **The duty in either proof.** Requiring [a way to comply](#a-way-to-comply) means at least one plan must be permitted. Once we rule out acting, only refraining remains. Neither proof needs uniformity to establish the prohibition. We use uniformity to compare general rules, including a rival in §2.

## Where could we disagree?<a id="what-would-we-have-to-accept-instead"></a>

Imagine you’re helping put on a school concert. In each example, ask what you would have to change: the description of what happened, the meaning of a word, or the rule for deciding what someone may do.

### Consistency: Is the piano in tune?<a id="a1-is-the-piano-in-tune"></a><a id="a1-can-the-very-same-ride-be-both-permitted-and-forbidden"></a>

The tuner hands you a report: “Middle C is in tune. Middle C is not in tune.”

“Before and after the repair?”

“No, at the same instant, by the same test. Both statements are true.”

### Uniformity: What’s the time limit?<a id="a2-whats-the-time-limit"></a><a id="a2-would-changing-the-names-change-the-verdict"></a>

Alice submits a four-minute recording. The audition panel says it’s too long. You change just the name on the file to Bob’s. Now it fits. “How do you work out the time limit?” you ask. “Three minutes for Alice. Five for Bob.”

### Joint willingness: Which take?<a id="a3-which-take"></a><a id="a3-may-alice-take-bobs-turn-anyway"></a><a id="a3-did-they-agree"></a><a id="a3-which-night-did-they-agree-on"></a><a id="a3-is-an-equal-chance-to-impose-enough"></a>

Alice and Bob record their duet twice. Both have a say in which take they enter for the concert. Once Alice submits one, Bob can no longer enter the other.

“Either take works for me,” says Alice.

“I’m happy for you to send the first,” says Bob, “but not the second.”

Consider a rule that permits Alice to submit either take. **Is there a take they could both agree to send?** Yes, the first.

Now check the rule’s other permission. **Could they both agree to Alice sending the second take?** Only if Bob changed his mind.

Both submissions fall within the scope of the joint willingness test: Alice makes the entry, and Bob loses the option of entering the other take. For **each** take the rule permits Alice to send, the test asks, “Could they both be willing for her to send **this one**?”

The first take passes that test. The rule still fails because it also permits the second. A critic could agree that the two players can’t both will the second submission on these facts and still think Alice may send it. To reject the premise, a critic needs only one such exception within its scope. It needn’t be this duet.

### A way to comply: How do you submit the form?<a id="a4-how-do-you-submit-the-form"></a><a id="a4-what-should-alice-have-done"></a>

The entry form has one box. Tick it and the screen says, “This box must be empty.” Leave it empty and the screen says, “This box must be ticked.” What would a correctly filled-in form look like?

### Standing: What’s it got to do with Bob?<a id="a5-whats-it-got-to-do-with-bob"></a><a id="a5-whom-did-we-forget-to-ask"></a>

Alice asks an engraver to carve her initials into the back of her violin. As he lifts it out of the case, she spots a familiar scratch.

“Wait! I picked up the wrong case. We’d better ask Bob first.”

“What’s it got to do with Bob?”

**“It’s his violin.”**

Even if Bob says yes, the engraver can turn down the job. But if owning the violin gives Bob no say at all, why ask him rather than the next person who walks past the shop?

### Initiation and defense: Who interrupted the song?<a id="a6-who-interrupted-the-song"></a><a id="a6-can-an-aggressor-veto-a-defense"></a>

Halfway through Bob’s song, Alice presses the mute button on his microphone. Bob presses it again so the audience can hear him. The stage manager counts two button presses and reports two interruptions. Which press started the interruption? Which ended it? We can distinguish the acts before deciding whether either person was entitled to press the button.

### Authorization: Who volunteered for the solo?<a id="a7-who-volunteered-for-the-solo"></a><a id="a7-when-would-a-yes-be-enough"></a>

The director announces, “We have four volunteers!” You ask how each one signed up.

- **Assent:** “She thought about it. She never gave me an answer.”
- **Freedom:** “He tried to click no. The form wouldn’t let him finish until he clicked yes.”
- **Information:** “She said yes. I told her the part was in the chorus.”
- **Capacity:** “My two-year-old says yes to every question. He can’t understand what I’m asking yet.”

How many volunteered? Each name on the list is missing a different condition for valid agreement. Now suppose the director admits this but says, “It’s still all right for me to make them sing.” That last claim challenges the authorization test: the director would permit an intervention even though the singers haven’t validly agreed.

Now return to the bicycle. **Whose answer counts?** That’s a question of standing. **Could both people will the ride if the owner’s answer is a firm no?** That’s a question about joint willingness. We still need to explain how the answer bears on permission.

## 1. The difference between asking and imposing

Bob leaves his bicycle unlocked and goes to sleep. He wants it left where it is for his own use. Alice knows this. She rides away without asking. Bob has done nothing: he has neither surrendered the bicycle nor tried to stop her. Yet something has changed for him. If he goes outside now, the bicycle is gone.

### 1.1. What changed for Bob?

Compare the same point in time in two histories. In one, Alice leaves the bicycle alone. In the other, she rides away. Only in the first is it still there for Bob. We call this difference a **loss of an option**. A lock changes how easy it is to cause the loss. It does not tell us what Bob authorized. We assume a standing objection to this use; we do not infer it from sleep, silence or a missing lock.

This example isolates the distinction between imposing an outcome and demanding performance. Alice can bring about the former without asking Bob to do anything. Compare a case in which someone does ask.

Alice wants company over ice cream. Bob declines. Alice can still eat her serving. What she loses is Bob’s company. Now suppose Alice makes Bob participate anyway. The two events frustrate a wish in each direction, but only the second changes what Bob does against his refusal.

The difference can be described without deciding whose wish matters more. Remove Bob’s refusal from the first story and ask whether Alice can eat her own serving. She can do so either way. Remove Alice’s compulsion from the second story and ask whether Bob participates. In this example the answer changes. The [ice cream test](experiments/Pursuit.lean) records exactly those facts. If Bob had also taken Alice’s serving away, we would have a different case.

This leaves a moral question. Does a rule that permits Alice to ask have to forbid her to compel? A rule can grant the first permission without granting the second. That proves the two permissions are distinct. It does not yet tell us which rules to accept.

In “Premise 4: Correction Requires Universal Preferences,” Molyneux argues that correcting someone presupposes that correcting the error would be preferable.[1] When discussing personal preferences, he argues that they cannot justly be imposed. In his murder test he addresses moral neutrality separately from moral goodness.[1] That separation matters: showing that nobody must do something still leaves open whether anyone may do it.

The distinction between wanting a thing and being entitled to impose it motivates the following reconstruction. We separate a test of the particular act from a test of the rule that permits it. Neither is a quotation from Molyneux.

### 1.2. The direct proof

Molyneux describes the conflict this way: “Stealing occurs when the desire for property is oppositional – when the thief wants the object, and the owner wants to retain it.”[5] He also argues that personal preferences cannot justly be imposed.[1] Here is one precise way to read the argument. It focuses on who is affected by **the same exercise of a permission**.

> **The moral premise (`Test`).** When someone initiates an intervention that removes an option from the person with standing over it, permission to intervene requires at least one way for both parties to will that very intervention together, holding the affected person’s settled position fixed.

**Whose say counts?** We assume that people have a say in what happens to their bodies and to property they legitimately own. We call this *standing*. Bob’s standing makes his answer relevant. It does not mean that only Bob has standing, or that his answer alone settles every question about the bicycle. In the case before us, it is the moral premise above that makes his settled objection decisive.

**Why accept that premise?** Suppose Alice’s only reason for taking the bicycle is that she wants to ride it. Bob wants to keep it available. Why should Alice’s wish authorize her to settle the matter for both of them? We regard giving her that priority merely because she acts first as an arbitrary inequality in moral standing. If Alice refrains, she goes without the ride she wanted. If she takes the bicycle, she removes an option Bob already had. That difference is why we ask whether both can will the taking itself.

A critic might reply that anyone may take an unlocked bicycle and anyone may stop a taking. That rule gives Alice and Bob the same liberties when they exchange places. Our objection concerns what happens **within this one encounter**. We take equal standing to require more than giving everyone a turn at imposing a preference. This is our reason for proposing the test, not a deduction from the fact that the same rule applies to everyone.

Why hold Bob’s position fixed? If the only defense of Monday’s taking is that Bob could agree on Tuesday, the defense establishes at most the possibility of a loan. The act we need to justify is taking the bicycle while his objection stands. Why restrict the premise to initiations? Applied to every frustrated wish, it would give an aggressor a veto over a defense. Whether the act is an initiation and whose option is at stake are facts the application must supply.

**What can we prove before choosing a moral rule?** At eight o’clock Alice wants to ride and Bob wants the bicycle left where it is. There is no outcome that gives both their first choice. Nor could they both will *this taking* while Bob’s refusal stands. These are different claims. The first compares two people’s present wishes. The second asks whether even a possible agreement to the taking could preserve Bob’s answer. Neither claim yet says what Alice may do.

Here is the [proof in four steps](slim/Imposition.lean):

1. **Establish the intermediate result.** Keep Bob’s settled no fixed. If both parties willed this taking, Bob would will it. His answer to the same question would have to be both yes and no. So they cannot jointly will this taking (`no_share`). This step mentions no moral rule.
2. **Check the scope of the joint willingness test.** Bob owns the bicycle and has standing over its use. Alice initiates the taking. At five past eight, Bob could use the bicycle if Alice left it there and could not if she rode away with it. The taking removes an option. Alice merely asking would not.
3. **Test permission.** Suppose Alice may take it. The joint willingness test (`Test`) then requires precisely the possibility of joint willing that step 1 ruled out. So the rule cannot permit the taking (`exclude_of_no_share`). This is the first moral verdict in the proof.
4. **Establish the duty.** For Alice to have a way to comply, the standard must permit at least one choice. Since the choices are taking and refraining, only refraining remains, and it must be permitted (`duty_of_exclusion`).

**Could someone accept step 1 and still permit the ride?** Yes. The [same-ride check](checks/ImpositionAudit.lean) (`same_ride`) holds the encounter fixed and compares two rules. The reciprocal rule of §6.8 lets Alice take the bicycle or leave it. It fails the joint willingness test. The rule of §5 passes the test and permits only leaving it. The disagreement is about what a permission must respect, not about whether Bob said no.

The combined results (`exclude` and `duty`) require no obligation for Bob to surrender, no obligation for Alice to exercise a permission and no premise about preserving agency or practical means. Bob need not resist.

### 1.3. What does this settle?

Consider the objection **B**: “I may take your bicycle although you owe me nothing.” The answer under `Test` is no. Keeping Bob’s duties out of the claim does not change the exercise of Alice’s permission. [The audit](checks/ImpositionAudit.lean) checks the completed taking under the reciprocal rule of §6.8, where both keeping and taking are optional. That rule fails `Test` (`reciprocal`). The proof does not presume it requires Bob’s cooperation.

The reverse direction matters. The model lets the prospective actor choose to act. The other person can be in favour, opposed, or unsettled. Only settled opposition prevents a shared willing profile (`share_iff`). Consequently, requiring `Test` is **equivalent** to forbidding all initiated losses of the specified kind over settled opposition (`price`). The contradiction in step 1 establishes an impossibility. The joint willingness test gives that impossibility its moral significance in step 3. Calling the latter a test of universality does not establish its authority.

A weaker claim says that Alice’s wish alone cannot create permission. Remove the wish and keep the rest of the facts fixed. If a rule already allowed the taking for another reason, it can still pass that weaker test. Section 2 supplies a concrete example (`rival_case`).

### 1.4. Which cases change the answer?

- **Unlocked bicycle.** `unlocked` allows the rule to read the lock, wakefulness, request and resistance facts. With standing opposition and a removal, no combination of the last three rescues the grant. `sleeping` checks the case with no request or resistance. A failed attempt that leaves access intact is not covered by this loss test.
- **Agreed loan or mere request.** The loan can remove access for the same period, but Bob agrees. Merely asking leaves access unchanged. Neither fails this test. Passing a necessary test does not by itself confer permission.
- **No settled position.** A possible yes is not actual consent. `limits` gives a rule that passes this test but allows a taking in the unsettled case. Sections 3–4 use a stronger standard.
- **Defense.** A qualifying response can frustrate the would-be taker. It is not an initiation in this example. `witness` checks one complete rule that allows both defense and abstention, and both an agreed loan and abstention. The rule supplies those permissions; the argument does not settle which responses qualify.
- **Opposed killing.** Replace the bicycle comparison with continued life at a fixed time if the actor refrains and its loss if the actor proceeds. With initiation and settled opposition given, `both` proves the two duties together. It does not infer a person’s will from a lack of consent, or classify emergency cases.

The rest of the paper tests alternatives. Sections 2–5 compare impartiality, opposition and valid authorization. Section 6 examines classification and enforcement. The latter are alternative arguments, not missing steps in the proof above.

## 2. A rule that treats everyone alike

Return to the bicycle. Assume Bob made it from previously unclaimed materials, kept it, and has neither transferred it nor made an agreement giving Alice use of it. Taking it would deprive him of its use. For the sake of the example, grant Alice her strongest factual point: taking it would save resources.

Consider a rule that ordinarily requires authorization for initiating an intervention but makes an exception for taking property when doing so saves resources. Apply the exception to anyone in Alice’s circumstances. If Alice had made the bicycle and Bob wanted to take it, the rule would give Bob the same answer.

Lean checks [this rival](proof/Audit.lean#L68) against the same bicycle case. It treats like cases alike, always leaves a permitted option and permits both taking and refraining here. Alice can refrain, so at least one of her choices passes the authorization test. Yet the taking fails both tests: Bob’s refusal rules out joint willingness and his lack of valid consent rules out joint authorization. [A uniform rule can leave a way to comply and still fail both permission tests](checks/ImpositionAudit.lean#L190-L199).

Now consider a rule that permits **nothing**. It treats like cases alike. Can you name a permission it gives that fails either test? There isn’t one. Yet Alice cannot comply even by leaving the bicycle alone. [The second check](checks/ImpositionAudit.lean#L201-L208) shows why we need a way to comply as well as a restriction on permission.

The difference between **one** and **every** is decisive. Finding one acceptable option tells us something about Alice’s menu of choices. It does not vindicate the other choices on the menu. To assess the permission to take, we must examine taking itself. A reason to endorse that stronger test might be that each permission purports to justify a particular choice. A critic can agree with that observation and still ask why justification must take the form of authorization by the recipient.

## 3. What the five descriptions mean

The [model](proof/Frame.lean) has two roles: initiator and recipient. It distinguishes initiation, defense and emergency. In a given case the initiator can perform the specified act or refrain. Valid authorization requires assent, freedom, information and capacity. Someone can appear to agree without meeting all four conditions.

The five descriptions have deliberately narrow meanings. The familiar names below are labels for inputs, not moral verdicts built into the input data.

- **Murder:** initiated premeditated killing without valid consent.
- **Rape:** initiated sexual contact without valid consent.
- **Child sexual abuse:** sexual contact initiated by an adult with a child. The model explicitly rules out the relevant capacity to consent, even if apparent assent is present.
- **Assault:** initiated bodily force without valid consent.
- **Theft:** initiated taking of another’s property without valid consent, interpreted here as the retained-use bicycle case above.

Four descriptions specify absence of valid consent. The fifth reaches that result through the capacity condition. Neither route requires evidence of physical resistance. [The examples](proof/Audit.lean#L43) show that all five descriptions have instances and that checking assent alone changes the child case.

Who has standing to authorize use of the bicycle is a separate question. The code records that it is another’s property; it does not reconstruct title from raw materials or adjudicate competing claims. Morgan Thomas’s jurisdiction approach explicitly addresses title, owner standing and enforcement in its account of the premises.[2] Its [Lean development](https://github.com/morganthomas/upb-fixed/tree/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6) includes a result about taking from an owner.[3] Our example starts after assigning that standing. A reader disputing Bob’s title can therefore identify precisely where the disagreement enters.

### Extending the list: what exactly is being prohibited?

Suppose Bob offers to give Alice the bicycle. Carol steps in to stop him. Bob’s consent to the gift is not consent to Carol’s interference. Conversely, if Bob declines to give it away, Alice cannot count her own willingness to receive it as his agreement. The same question applies to both cases: **which act is under review, and whose decision about that act is being overridden?**

The [standalone proof](slim/Prohibitions.lean) applies one test to the original five and the following cases from our [earlier exchange model](archive/0.1/Appendix.lean). Attack and unauthorized taking correspond here to assault and theft. The names overlap; we do not count them twice.

- **Forced labour and coercion:** the affected person is not free to decide. Apparent agreement does not supply the missing freedom.
- **Deceptive taking:** the deception leaves the holder uninformed about the transfer. A lie unrelated to the decision is not enough for this application.
- **Interference with peaceful choices:** the affected person has not assented to a new intervention stopping their own use of property, refusal, gift, agreed trade, performance of a promise, voluntary association, departure or abstention. Declining to trade is different from stopping two willing people from trading. The result does not require anyone to make a gift or keep every promise.
- **Interference with a qualifying defense:** for each of the five earlier intrusion types, the proof covers a further intervention against the defender when that intervention is itself an initiation and the defender does not assent. It does not establish that every such intervention is an initiation. In particular, a claim of self-defense does not settle whether the response qualifies.

These are factual conditions on applications, not conclusions inferred from the names. The earlier model used an independent-grounds test and a separate treatment of enforcement. The [comparison proof](checks/Replay.lean) checks every entry in its lists against the new conditional theorem; it does not identify the two models. Unlike the old exchange argument, the short proof by itself gives no positive permission to trade or to defend. One way to see why: a rule permitting only abstention would satisfy both hypotheses below.

## 4. The proof and the price of its premise

Suppose Bob refuses the loan on Monday and agrees on Tuesday. Tuesday’s agreement might justify Tuesday’s loan. It cannot serve as Bob’s authorization for Monday’s taking. Similarly, a world in which Alice agrees to an act and another in which Bob agrees do not give us one world in which both agree to it.

Our **same-act test** asks whether one realization of the specified act could have valid decisions from both roles, without changing the recipient’s actual decision. We allow the initiator to choose the act. We do not replace Bob’s decision, the act, or the option under review.

The [five-duty theorem](proof/Direct.lean#L96) has two explicit hypotheses about the rule:

1. **A permitted alternative exists (`Live`).** In every case the rule permits at least one of the two plans.
2. **Permission requires joint authorization (`Covers`).** If the rule permits performing an initiated intervention, that intervention must pass the same-act test.

Here is the argument for the bicycle. Suppose the rule permits taking. By the second hypothesis there must be one realization of that taking in which both parties validly authorize it. But Bob’s lack of valid authorization is a fact of this very case. The supposed realization both has and lacks his valid authorization. So the rule cannot permit taking. By the first hypothesis at least one plan is permitted. With only two plans, refraining must be permitted and is the only permitted choice.

Here are the three steps in Lean. You can stop after any one and see what has been established.

1. **Definitions and case facts.** Four descriptions specify the absence of valid consent. In the fifth, the capacity condition rules it out. [None of the five admits joint authorization](proof/Direct.lean#L35-L53) (`blocked_joint`). This statement mentions no moral standard.
2. **Apply the authorization test.** A permission would require the very joint authorization that step 1 excludes. [The standard cannot permit the act](proof/Direct.lean#L73-L88) (`exclude_target`). We haven’t yet required a way to comply.
3. **Require a way to comply.** There must be a permitted choice. On the two-plan menu, [refraining is now a duty](proof/Direct.lean#L60-L71) (`only_refrain`). With a third option, excluding one would no longer select a unique remaining plan.

### Have we derived the authority of consent?

There is a useful reverse check. If joint authorization is possible, the recipient’s fixed decision must be valid. Conversely, if that decision is valid, keep it and supply a willing, informed, free and capable initiator. The model places no further obstacle in the initiator’s way. That constructs the required joint realization.

Consequently, [the two conditions are equivalent](proof/Audit.lean#L27):

> Every permitted initiation passes the same-act test **if and only if** every permitted initiation has valid recipient consent.

This equivalence is the main limit on the argument. Consent is a necessary condition here, not a sufficient reason to permit anything anyone agrees to. The premise is stronger than using refusal to break a tie between otherwise equal alternatives. It excludes the bicycle taking even when we grant the resource saving. A proof that used it as a tie-breaker alone would need to establish a tie in the first place.

The proof needs no premise about preserving agency, practical means or overall happiness. Nor does it need a separate assertion that each target lacks any independent justification. The general consent requirement does the moral work instead. The reverse check makes that commitment visible.

## 5. What preferability adds

One way to interpret correction is to ask of every rejected plan: what should the person do instead, and why? Our [rule-level reconstruction](proof/Frame.lean) requires a permitted plan in each case, the same verdict in like cases, no strictly better alternative to an accepted plan, and a finite sequence of improvements from each rejected plan to an accepted one. Public answers must agree with those choices. This formalizes a way of testing a proposed comparison. It does not select which considerations count as improvements.

For a concrete comparison, rank plans that pass the test above those that fail. Refraining passes. In the bicycle dispute, taking fails. The [complete rule](proof/Direct.lean#L197) built from that comparison answers every permission question and excludes all five target acts. The [controls](proof/Audit.lean#L54) allow both proceeding and refraining in an agreed transfer. They also allow either choice in a modeled defensive response, despite the attacker’s opposition. This is consistent with Molyneux’s distinction between permitting self-defense and requiring it.[1] The model assigns the defensive context; it does not decide which real responses qualify or settle emergencies.

What if we choose another comparison? The resource-saving exception fails the original ranking but [passes a changed ranking](proof/Audit.lean#L90). Holding the comparison fixed, [opposite verdicts cannot both pass](experiments/Verdict.lean). There is no inconsistency here. The dispute concerns what makes one plan preferable. The more general [priority result](proof/Direct.lean#L149) identifies a sufficient answer: whenever an initiation fails joint authorization, refraining must strictly outrank it. That priority is a premise of the result.

## 6. Can everyone be permitted to steal?

### 6.1. Can everyone be required to steal?

Bob owns a lighter. Doug takes it over Bob’s objection. Molyneux asks whether both men could be doing what is right if each had to steal this lighter at that moment.[1] Doug can take another person’s property. Bob cannot steal his own property. This refutes the command for **both people, one object, one occasion**. It does not refute the prediction that each might steal a different object some day.

Now Bob takes it back. Is this a second theft? Molyneux distinguishes recovering the lighter from stealing it.[1] Our [lighter model](slim/Book.lean) records who holds the lighter separately from who owns it. `recovery` checks both possibilities: if Bob kept title, the return is not theft; if title passed to Doug, the same physical return against Doug’s will counts as theft. We supply the title in each case. Doug’s possession alone decides neither question.

For murder, Molyneux also considers a person alone on an island.[1] An unconditional duty to murder would require even that person to have another victim. `island` proves that a one-person population fails this test. This avoids speculation about whether two deaths can occur simultaneously. Neither example addresses a duty restricted to eligible people when an opportunity arises. Applying these examples to the whole category of moral goodness requires the **unconditional** reading of that category.

### 6.2. Does the thief affirm and deny property rights?

Molyneux argues that a thief who justifies taking by denying property rights cannot then invoke those rights to keep what he took.[1] Suppose Doug says, “My desire to keep the lighter gives me a right to exclude you, but yours gave you no such right.” If the grounds really are identical, the theory grants Doug a right, extends it to Bob by equal treatment, and denies it to Bob. `property_conflict` proves this contradiction. Equal treatment of like claims does not mean the two men have identical titles.

There is a second contradiction. A rule cannot both let every nonholder take the lighter and protect Doug against Bob taking it back. `no_protected_access` proves that much. But Doug might want the lighter without claiming protection. The [open-access example](checks/BookAudit.lean) lets Doug take it and Bob recover it. Neither is guaranteed continued possession. This rule permits every theft in the lighter model, even though both people cannot steal simultaneously. It denies the premise that permission to take gives the taker a protected right to retain. That is a dispute about what a justification commits Doug to, not about how strongly he wants the lighter.

### 6.3. Why rejecting a command is only the first step

Molyneux distinguishes seven categories: good, aesthetically positive, personally positive, neutral, personally negative, aesthetically negative and evil.[1] In the first test, subsection 3, he expressly rejects **may** as well as **must** for forcibly imposing personal preferences, appealing to the absolute character of moral rules.[1] In the murder test he separately excludes neutrality because the act is inflicted on someone else.[1]

Our [classification proof](slim/Book.lean) keeps all seven names but asks only what a person may do. We read good as requiring performance, evil as requiring abstention, and the other five as leaving both choices open in the moral sense. Those choices need not be equally polite or equally attractive. Each case must receive a classification that agrees with the permissions. A rule that simply stays silent has not supplied one.

### 6.4. Where “may” is excluded

The reconstruction puts two restrictions on classification:

1. **Good:** the unconditional demand must pass its feasibility test. The lighter and the island eliminate this answer for the two commands above.
2. **The five middle answers:** an initiation that imposes a choice on another person cannot fall into any of them. Excluding just the category called “neutral” would leave four alternatives.

`from_absolute` spells out one way to defend the second restriction. Suppose permitting an imposed initiation counts as justifying its enforcement. Suppose further that such justified enforcement must be obligatory for the initiator, not optional. Then the five middle answers all fail: each would still let the initiator refrain. These are our explicit assumptions, not a quotation or a derivation from impartiality. In particular, an absolute rule **permitting** an action in every like case need not **require** anyone to perform it. We do not apply this argument to defensive responses.

For an act that fails the first test and counts as an imposition, only prohibition remains. `theft_and_murder` proves the duty to refrain in every corresponding case of Section 3, given those classifications and imposition facts. The permission to refrain comes from the surviving classification itself. This proof does not use Section 4’s `Covers`, the property argument, or a ranking of plans.

### 6.5. The reciprocal-permission objection

Suppose we try to replace the consent requirement with an argument about conflicting preferences. The distinction between a liberty and a claim helps here. A liberty to act does not, just by itself, give its holder a claim that someone else must cooperate. Wenar and Cruft explain the difference in their discussion of rights.[4]

Imagine a switch with two mutually exclusive settings. Alice and Bob each want a different setting and have refused the other’s setting. A single press installs the operator’s choice. Simultaneous presses cancel. Suppose either person is allowed to install their setting, neither is owed success, and both can abstain.

If both are **owed** their outcome, there is no way to meet both demands. If either **may** succeed, Alice’s lone press is one permitted outcome and Bob’s lone press is another. They need not occur together. The [reciprocal rule](experiments/Verdict.lean) permits completed overrides, not merely failed attempts. It passes the weaker tests under its own comparison while failing the requirement on every permitted act. The switch tests that inference; it does not equate a contested device with a person’s body.

Two further checks clarify what the objection establishes:

- [Pursuing a preference](experiments/Pursuit.lean) need not include permission to impose it. If personal preferences are non-enforceable, one cannot cite the preference itself as an enforcement license. Excluding that reason does not exclude every possible permission.
- [Resistance](experiments/Refusal.lean) can be available without protecting bare refusal. Consider a rule that permits an override only if the recipient could have prevented it. Someone unable to resist is protected by the rule; someone able to resist can do so. Everyone has a way out, yet the rule still licenses overriding an able person who simply says no. Neither this experiment nor an assumption about unused defenses enters the five-duty proof.

### 6.6. Which step changes the verdict?

Return to Alice and Bob. In [the audit](checks/BookAudit.lean), `bike_rival` keeps the refused bicycle taking, the resource saving, the requirement that a positive command be feasible, and the rule’s equal treatment of like cases. Remove the restriction on the middle categories for this taking and the rule can call it neutral. Both taking and refraining are then permitted. Restore the restriction and the very same rule cannot supply a valid classification for the taking. Conversely, `no_positive_test` shows why the middle restriction alone would leave a mandatory imposition available.

`cost` checks the argument backwards. Fix a case that fails the positive test and counts as an imposition. On those facts, **having a classification that passes both tests is equivalent to a duty to refrain**. In reverse, a duty to refrain already fits the last category. This measures the strength of the combined requirements on those cases. It does not make the philosophical argument for the requirements circular.

Can the method cover all five descriptions? `five_by_elimination` does so with two explicit choices: test only the positive command for shared valid authorization, and count each targeted initiation as imposed. The [witness](checks/BookAudit.lean) uses lack of valid authorization for this broader reading of imposition. This covers incapacity even without a spoken refusal, a step not established by the lighter example. The same rule leaves both the agreed transfer and the defensive response optional. The proof does not classify real emergencies or establish title.

### 6.7. Does the permission itself pass UPB?

Molyneux expressly rejects the suggestion that personal preferences *may* be violently imposed, contrasting it with *must* in the first test, subsection 3.[1] In *Essential Philosophy*, his $10,000 example asks what happens if both people have the right to impose conflicting desires. In the theft discussion he also asks whether the owner can will the taking while it remains against the owner’s will.[5] These are reasons to test permission directly. We distinguish three readings; the formal tests are ours.

**First, justify the rule.** Fix what counts as a decisive reason for one plan over another. Call an answer supported if some rule passing Section 5’s test explicitly gives it. Every express permission of a passing rule is then supported: the rule itself is a witness. More importantly, two passing rules cannot disagree on a question that both answer. A permission supplies an accepted way to exercise it. A ban would reject that very plan and so require a first decisive improvement, contradicting the first rule’s acceptance of it. This is `consistent` in [Enforcement](slim/Enforcement.lean). It applies even to two incomplete rules.

That argument does not tell us which reasons count. With the resource-saving comparison, the bicycle permission has a passing rule behind it even though Bob refuses. With the consent comparison that same rule fails. `old_rival` checks both verdicts. In `will_gap` we separately fix opposition in the earlier psychological test: there is no possible shared willing of the opposed taking, though shared willing of abstention is possible. This test holds opposition fixed by design; it does not infer a psychological state from missing authorization.

**Second, test the exercise.** Require that each publicly supportable permission for an initiation admit joint authorization of that very act. This suffices for all five duties given a live standard whose report passes (`five_from_exercise`). But if that report is complete, its answers are exactly the supported answers. The proposed test is then equivalent to `Covers` and, in the original model, to requiring valid recipient consent for each permitted initiation (`exercise_cost`, `original_cost`). We have not obtained a weaker foundation by moving the word “permission” into a public rule.

### 6.8. What exactly may Alice enforce?

**Third, test the demand being enforced.** Molyneux distinguishes enforceable moral preferences from other preferences and argues that self-defense is valid but need not be exercised.[1] This suggests a different reconstruction from §6.4. Instead of asking whether Alice must act, ask what Bob must refrain from doing if Alice is entitled to stop him.

> Proposed condition (`Warrant`): if a rule permits an intervention as enforcement against particular conduct, a rule passing under the same reasons must prohibit that conduct.

Return to the bicycle. Grant Bob the liberty to keep withholding it. He need not resist. Suppose we count Alice’s attempt to take it over his refusal, and the completed taking, as enforcement against that continued withholding. Apply the condition to each. Permission would require a supported ban on Bob’s withholding, but the passing rule already permits that very choice. The contradiction excludes each grant. A complete rule must explicitly prohibit each act, and a live two-choice standard leaves refraining available (`no_override`). Silence would not by itself be an express prohibition (`silence`).

Now apply the condition in the other direction. If Bob blocks an attempted taking, the conduct he stops is the attempt, which the protective rule already prohibits. He may defend or decline. This shows compatibility, not that the condition alone guarantees defensive permission: the example supplies the permission. It also leaves an agreed transfer optional. Bob’s title is given throughout.

The [audit](checks/EnforcementAudit.lean) uses the original abstract rule test on a smaller set of questions, each with the alternatives act and refrain. It swaps the two names without changing the answers. These are conditional permissions, not a simulation of the struggle or a guarantee of success. Each rule has its **own** comparison, constructed to favor the plans it accepts. The exercise tests what the formal requirements allow, not whether those comparisons have independent moral authority.

- `reciprocal_case`: the owner may withhold or resist; the other person may attempt or complete the taking. Each may abstain. Falsely recording assent is prohibited. The rule passes the abstract test but fails the proposed condition for both taking and defense against a permitted attempt.
- `protected_case`: both enforcement checks pass. The defensive permission is a positive example where the condition actually has to supply a supported ban.
- `distinct`: prohibiting active resistance still leaves quiet withholding permitted. A ban on resistance cannot substitute for a ban on withholding.
- `without_liberty`: a rule forbidding the owner to withhold can satisfy both enforcement checks while permitting the taking. That is why the liberty to withhold is a separate input.

**What remains disputed?** A taker might say, “I’m not claiming you owe me the bicycle. I’m saying I may take it even though you may keep it.” Nothing in the abstract rule test classifies a physical override as enforcement of a binding demand. The selection of the conduct being stopped and the demand for a supported ban are substantive. `local_cost` checks the reverse direction: once the contrary conduct is permitted under a passing rule, the proposed condition for that particular link is equivalent to excluding that intervention’s permission. If the grant is absent, the conditional requirement is automatically satisfied. This is a local equivalence, not a claim that every general theory of enforcement is circular.

### 6.9. Can the duty stand without the permission?

Suppose Alice says, “I am entitled to enforce the demand that you stop withholding your bicycle.” What must she establish about **Bob’s** conduct? Compare that with “I may try to take it, but you owe me nothing.” The second speaker denies that she is collecting on an obligation. Whether she can coherently say this is the question, not something to decide by naming her act.

Molyneux writes that “morality is defined as an enforceable subset of UPB” and that “universally preferable” translates to “objectively required.” He also calls any theory justifying or denying the use of violence a moral theory.[1] Testing a theory that permits Alice to act and testing the demand that Bob stop withholding do different work. We reconstruct the stronger reading by applying the subset condition to **the precise demand imposed on Bob**. We do not infer a moral requirement from whatever might be necessary for Alice to achieve her private goal.

**Proof.** Fix a public standard and the alternatives open to Bob, without removing a choice merely because Alice could prevent it. Suppose the demand is justly enforceable. On this reading:

1. Bob has at least one morally permitted way to comply (`Admissible`).
2. Compliance cannot be merely optional: the standard cannot allow both compliance and noncompliance (`NotOptional`).

If Bob had a permitted way to keep withholding the bicycle, that way and the permitted way to comply would make compliance optional. This contradicts 2. So every permitted plan avoids withholding. That is a duty on Bob, not a duty on Alice to intervene. Conversely, if Bob may withhold, Alice cannot justly enforce that demand. Neither inference requires Bob to resist.

**What “independent” means here.** [Demand](slim/Demand.lean) proves that the rule reporting only the prohibition, with no entry granting anyone permission, passes the same public test (`independent`). There is also an exact check using just Bob’s alternatives: given a passing standard, a ban is supportable if and only if every plan exhibiting the conduct has a decisively better alternative (`criterion`). In one direction, take the first step in the correction of a rejected plan. In the other, such a step rules out acceptance. Even changing comparisons elsewhere cannot defeat this ban if the local improvements survive and some standard still passes (`invariant`). This is independence from the permission entry, **not** proof that the reasons themselves were chosen independently, that the duty predates all changes in circumstances, or that anyone has actually supplied those reasons for Bob.

**Application and limit.** `Scope` says that permission for the specified intervention would make the exact demand justly enforceable. With this link, `warrant` derives §6.8’s original `Enforcement.Warrant`. `Tests.bicycle` then rules out the attempt and the taking given Bob’s liberty, both links and a complete passing rule. `Tests.defense` checks the opposite direction: under the protective comparison there is a separate reason to reject the attempt, while Bob may defend or abstain. This does not make every duty enforceable or justify every means of enforcement.

The [reverse checks](checks/DemandAudit.lean) locate the cost. `price` in [Demand](slim/Demand.lean) shows that 1 and 2 together amount to support for a prohibition for each demand classified as enforceable. If we may freely select that class, finding one class satisfying both conditions and all the links is equivalent to the original warrants (`scope_price`). So the two conditions explain the demand reading rather than weaken it. `Tests.paired` shows why the distinction matters. The reciprocal rule can recognize an enforceable demand against falsifying assent, satisfy both conditions for its recognized demands and still allow both withholding and taking. It rejects the link from taking to the enforceability of surrender. The protective rule allows a real case of enforcement against an attempt. Each example uses its own fixed comparison. These are counterchecks on the reconstruction, not a refutation of every interpretation of UPB.

## 7. Conclusion

Keep Bob’s refusal fixed. **Could they both will this ride?** No. That follows from the meaning of joint willingness. **May Alice ride?** The joint willingness test says no when she initiates the loss of an option over which Bob has standing. **Must she refrain?** Yes, if the standard leaves a way to comply and those are the only two choices. Alice can take the bicycle without Bob doing anything, so this argument rules out the reciprocal permission B even when Bob is asleep. It takes title as given.

The five-duty proof makes a different commitment. It requires valid authorization even where there is no settled refusal. We can define authorization and prove which acts lack it without settling why every permitted initiation must have it. That last requirement is the authorization test.

The open question is **why a rule permitting an initiated loss must answer to the affected party’s settled opposition**. Uniformity does not supply that principle, and ignoring the initiator’s private wish does not supply it either. The equivalence in §1.3 shows exactly where accepting the principle changes the result. Readers who accept it need no further argument about surrender. Readers seeking a deduction from impartiality alone have a checked counterexample to that inference.

## Reproduction

For §1 see [Imposition](slim/Imposition.lean), [the cases and counterexamples](checks/ImpositionAudit.lean) and [all 23 checks](checks/ImpositionChecks.lean). `from_consent` and `strictly_weaker` compare the two tests on original policies extended to records where settled opposition excludes assent. Those policies cannot read extra facts beyond their original scene. `limits` uses an event-sensitive rule instead.

For §6.9 see [Demand](slim/Demand.lean), [DemandAudit](checks/DemandAudit.lean) and [DemandChecks](checks/DemandChecks.lean). For §§6.7–6.8 see [Enforcement](slim/Enforcement.lean), [the four rules](checks/EnforcementAudit.lean) and [the checks](checks/EnforcementChecks.lean). For §§6.1–6.6 read [Book](slim/Book.lean), [BookAudit](checks/BookAudit.lean) and [BookChecks](checks/BookChecks.lean). Run `python3 verify.py --log replay.txt` from the project root. The `--core` shortcut checks only the earlier argument.

For the broader consent argument start with [the standalone proof](slim/Prohibitions.lean). `Slim.invalid` identifies the missing condition for valid authorization. `Slim.exclude` uses `Covers` to exclude permission. `Slim.prohibitions` adds `Live` to obtain the duty to refrain. The [replay](checks/Replay.lean) proves the original five-duty statement on its original domain and compares the two versions of `Covers` in both directions. The [reading guide](README.md) separates this proof from the ranking argument, the regression tests and the earlier paper. The [audit log](verification.txt) prints theorem types and logical axiom dependencies. A report of no axiom dependencies leaves the hypotheses in those statements in place.

## Sources

[1] https://freedomain.com/freedomain_books/universally-preferable-behaviour-a-rational-proof-of-secular-ethics/full-text — Stefan Molyneux. Universally Preferable Behaviour: A Rational Proof of Secular Ethics. See the Foreword, “The ‘Null Zone’,” “The Future” and “Conclusions” for the aims of the project. For the argument, see “UPB: Ethics or Aesthetics?”, the phrases “objectively required” and “enforceable subset of UPB”, “Premise 4: Correction Requires Universal Preferences,” the first test §3, the murder test, “Testing ‘Theft’,” and “Self-Defense.”
[2] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/Limitations.md — Morgan Thomas. Known Limitations of the Jurisdiction-Route Formalization. Revision dcd00d6.
[3] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/UPBJurisdiction.lean — Morgan Thomas. UPBJurisdiction.lean. Revision dcd00d6, especially JurisdictionUPB and no_take_from_owner.
[4] https://plato.stanford.edu/entries/rights — Leif Wenar and Rowan Cruft. “Rights.” Stanford Encyclopedia of Philosophy, 2025 revision. See the discussion of privileges and claims.

[5] https://freedomain.com/freedomain_books/essential-philosophy/full-text — Stefan Molyneux. Essential Philosophy. See “Theft and Universally Preferable Behaviour” and the $10,000 example in “Ethics Are Subjective.”
