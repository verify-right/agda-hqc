1. Use constructive proofs. Avoid additional axioms; document any exceptions. (program extraction friendly)
2. Make human friendly tutorial explaining mathematics. (human understanding)
3. Link standard mathematical concepts to accessible references. (references)
4. Show previous work, related work, similar developments in other proof assistants. (references, alternatives)
5. Reuse existing Agda libraries. (connect to others work, DRY)
6. Human review everything; Make all docs human friendly. (human understanding)
7. Small commits focused on one change. (human understanding)
8. Write documentation as a researcher would: state results, assumptions and references directly. (honesty; references)
9. Document mathematical reasoning, not development history. Keep decision log. (no AI slop)
10. Do not repeat information across documents, except tutorials. (DRY)
11. Do not present aliases, reused proofs or reformulations of established mathematics as original contributions. (honesty)
12. After each PR, identify reusable algebraic and categorical abstractions, their laws and universal properties, previous results. Refactor proofs to demonstrate reuse. (refactor)
13. For each data structure, investigate type theory rules: dependent introduction, elimination and computation rules, include formation and uniqueness (η) rules where applicable. Use them to simplify proofs. (refactor)
14. Prefer sums, products and indexed types. Make invalid states unrepresentable.
15. Use the weakest sufficient assumptions and parametric polymorphism.
16. Minimize primitive definitions. Derive operations and properties rather than defining them independently.
17. Prefer compositional abstractions, homomorphisms and equational reasoning.
18. Keep definitions and proofs small, transparent and independently reusable.
19. Separate specifications from optimized implementations; prove their equivalence.
20. Include executable examples demonstrating the computational content of proofs.
21. Every commit must type-check. Never weaken existing theorem statements merely to simplify proofs.
22. Avoid speculative abstractions. Demonstrate their value by eliminating existing code or proofs.
23. Design coherent calculi. Define minimal syntax, composition operators, semantics and equational laws. Derive higher-level operations.
24. Ensure closure under composition. Composing valid objects should preserve their relevant invariants.
25. Prefer canonical constructions. Investigate free constructions, initial algebras, adjunctions and universal properties.
26. Make equivalence explicit. Distinguish definitional, propositional, algebraic and observational equality.
27. Separate syntax from semantics. Support multiple interpretations of the same mathematical structure and prove their correspondence.
28. Prefer orthogonal primitives. Each primitive should contribute expressive power not already available through composition.
29. Preserve abstraction boundaries. Prove results against interfaces and laws, independently of representations.
30. Cite original mathematical sources and corresponding formalized theorems using stable links and exact names, rather than temporary development artifacts or internal research identifiers.
31. Review documentation independently of the development. If a sentence can be deleted without losing mathematical or practical information, delete it. If a simpler expression preserves its exact meaning, use it.
32. Use precise mathematical and technical terminology, but express ideas in plain, direct English. Prefer familiar words, active verbs and short sentences. Avoid inflated language, unnecessary abstractions and vague claims.
33. Every sentence must contribute a mathematical fact, explanation, assumption, design rationale, reference or practical instruction. Delete sentences that add no information.
34. Before committing, review all new and modified prose against these rules. Remove development commentary, redundancy and unnecessary complexity.

