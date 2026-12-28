/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/Monoidal/Homology/Connecting.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.CategoryTheory.GradedObject.Monoidal
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# The cross product and connecting morphisms

Let `K` be a homological complex and `S : 0 ⟶ L₁ ⟶ L₂ ⟶ L₃ ⟶ 0` a short exact sequence of
homological complexes in an abelian monoidal category `C`, with a shape `c` carrying tensor signs.
Tensoring `S` on the left with `K` gives a short complex `K ⊗ L₁ ⟶ K ⊗ L₂ ⟶ K ⊗ L₃`
(`HomologicalComplex.tensorLeftShortComplex`).  When it is again short exact, the connecting
morphisms of the two long exact homology sequences are related by the homology cross product:
for a class `x ∈ Hₚ(K)` and `y ∈ H_q(L₃)`,

`δ (x × y) = ε(p) • (x × δ y)`,

where `ε(p)` is the sign of the vertical differential of the tensor product of complexes (so
`(-1)^p` for chain complexes indexed by `ℕ`).  The sign arises because the differential of `K ⊗ L`
acts on `x ⊗ y` by `d x ⊗ y + ε(p) • x ⊗ d y`.  Tensoring `S` on the right with `K` instead,
the connecting morphism of `S ⊗ K` sends `x × y` to `δ x × y` for `x ∈ Hₚ(L₃)` and `y ∈ H_q(K)`,
with no sign.

This is the compatibility of the cross product with the boundary maps of a pair, and it is the
input which identifies the connecting morphisms in the proof of the Künneth formula.

## Main definitions and results

* `HomologicalComplex.tensorLeftShortComplex`: the short complex `K ⊗ S`.
* `HomologicalComplex.shortExact_tensorLeftShortComplex`,
  `HomologicalComplex.shortExact_tensorLeftShortComplex_of_degreewise`,
  `HomologicalComplex.shortExact_tensorLeftShortComplex_of_preservesFiniteLimits`: `K ⊗ S` is
  short exact when `S` is split in each degree, or when each pairwise tensor product
  `K.X p ⊗ S.X q` (in particular, when tensoring with each term of `K` is exact) and the
  coproducts forming each degree of `K ⊗ S` are exact.
* `HomologicalComplex.tensorRightShortComplex`,
  `HomologicalComplex.shortExact_tensorRightShortComplex`,
  `HomologicalComplex.shortExact_tensorRightShortComplex_of_degreewise`, and
  `HomologicalComplex.shortExact_tensorRightShortComplex_of_preservesFiniteLimits`: the
  corresponding short complex `S ⊗ K` is short exact under the same conditions.
* `HomologicalComplex.homologyCross_comp_δ`: the connecting morphism of `K ⊗ S` on a cross
  product.
* `HomologicalComplex.homologyCross_comp_δ_right`: the connecting morphism of `S ⊗ K` on a cross
  product, `δ (x × y) = δ x × y`, with no sign.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, proof of Theorem 3.6.3, where
  the connecting morphism is computed in the same way.
* A. Hatcher, *Algebraic Topology*, Section 3.B, the relative cross product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

section ShortComplex

variable (K : HomologicalComplex C c) (S : ShortComplex (HomologicalComplex C c))
  [HasTensor K S.X₁] [HasTensor K S.X₂] [HasTensor K S.X₃]

/-- The short complex `K ⊗ S.X₁ ⟶ K ⊗ S.X₂ ⟶ K ⊗ S.X₃` obtained by tensoring a short complex
of homological complexes on the left with `K`.  It is reducible, so that its terms are seen to be
the tensor products `tensorObj K S.Xᵢ` when stating results about its homology. -/
@[simps]
abbrev tensorLeftShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (tensorHom (𝟙 K) S.f) (tensorHom (𝟙 K) S.g) (by
    rw [tensorHom, tensorHom, ← mapBifunctorMap_comp, Category.comp_id, S.zero]
    ext
    simp)

variable {S} in
/-- Tensoring on the left with `K` yields a short exact sequence of complexes when each pairwise
tensor product `K.X p ⊗ S.X q` is short exact and the coproducts over the pairs `p + q = n`
forming the tensor product are exact. -/
lemma shortExact_tensorLeftShortComplex_of_degreewise
    (h : ∀ p q, ((S.map (eval C c q)).map (tensorLeft (K.X p))).ShortExact)
    [∀ n, HasColimitsOfShape (Discrete (ComplexShape.π c c c ⁻¹' {n})) C]
    [∀ n, HasExactColimitsOfShape (Discrete (ComplexShape.π c c c ⁻¹' {n})) C] :
    (tensorLeftShortComplex K S).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  -- in degree `n`, `K ⊗ S` is the coproduct of the sequences `K.X p ⊗ S.X q` with `p + q = n`,
  -- which are short exact
  let T : ShortComplex (GradedObject (I × I) C) :=
    ShortComplex.mk
      (X₁ := ((((curriedTensor C).mapBifunctorHomologicalComplex c c).obj K).obj
        S.X₁).toGradedObject)
      (X₂ := ((((curriedTensor C).mapBifunctorHomologicalComplex c c).obj K).obj
        S.X₂).toGradedObject)
      (X₃ := ((((curriedTensor C).mapBifunctorHomologicalComplex c c).obj K).obj
        S.X₃).toGradedObject)
      (fun x ↦ K.X x.1 ◁ S.f.f x.2) (fun x ↦ K.X x.1 ◁ S.g.f x.2)
      (funext fun x ↦ (whiskerLeft_comp _ _ _).symm.trans (by simp [← comp_f]))
  have hT := GradedObject.shortExact_mapMap T (ComplexShape.π c c c) n fun ⟨p, q⟩ ↦ h p q
  refine ShortComplex.shortExact_of_iso ?_ hT
  -- the summand inclusions of `K ⊗ S` in degree `n` are those of the coproducts over the fibre
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ h ↦ ?_)
    (GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ h ↦ ?_)
  · dsimp
    rw [Category.id_comp, Category.comp_id]
    refine ((ι_tensorHom _ _ p q n h).trans ?_).trans (GradedObject.ι_mapMap T.f _ (p, q) n h).symm
    simp only [id_f, id_tensorHom]
    rfl
  · dsimp
    rw [Category.id_comp, Category.comp_id]
    refine ((ι_tensorHom _ _ p q n h).trans ?_).trans (GradedObject.ι_mapMap T.g _ (p, q) n h).symm
    simp only [id_f, id_tensorHom]
    rfl

variable {S} in
/-- Tensoring on the left with `K` preserves short exact sequences of complexes when tensoring with
each term of `K` is exact and the coproducts over the pairs `p + q = n` forming the tensor product
are exact; for instance for complexes of modules whose terms in `K` are flat, or when each degree
of the tensor product has finitely many summands. -/
lemma shortExact_tensorLeftShortComplex_of_preservesFiniteLimits (hS : S.ShortExact)
    [∀ p, PreservesFiniteLimits (tensorLeft (K.X p))]
    [∀ p, PreservesFiniteColimits (tensorLeft (K.X p))]
    [∀ n, HasColimitsOfShape (Discrete (ComplexShape.π c c c ⁻¹' {n})) C]
    [∀ n, HasExactColimitsOfShape (Discrete (ComplexShape.π c c c ⁻¹' {n})) C] :
    (tensorLeftShortComplex K S).ShortExact :=
  shortExact_tensorLeftShortComplex_of_degreewise K fun p q ↦
    ((shortExact_iff_degreewise_shortExact S).1 hS q).map_of_exact (tensorLeft (K.X p))

end ShortComplex

section TensorRight

variable (K : HomologicalComplex C c) (S : ShortComplex (HomologicalComplex C c))
  [HasTensor S.X₁ K] [HasTensor S.X₂ K] [HasTensor S.X₃ K]

/-- The short complex obtained by tensoring a short complex of complexes on the right. -/
abbrev tensorRightShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (tensorHom S.f (𝟙 K)) (tensorHom S.g (𝟙 K)) (by
    rw [tensorHom, tensorHom, ← mapBifunctorMap_comp, Category.comp_id, S.zero]
    ext
    simp)

/-- Tensoring on the right preserves short exact sequences of complexes which split in each
degree. No flatness of the terms of the tensor factor is required. -/
lemma shortExact_tensorRightShortComplex (hS : S.ShortExact) [∀ p, IsSplitMono (S.f.f p)] :
    (tensorRightShortComplex K S).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hp p := (shortExact_iff_degreewise_shortExact S).1 hS p
  let σ p := ShortComplex.Splitting.ofExactOfRetraction _ (hp p).exact
    (retraction (S.f.f p)) (by simp) (hp p).epi_g
  exact ShortComplex.Splitting.shortExact
    { r := mapBifunctorDesc fun p q h ↦ ((σ p).r ▷ K.X q) ≫ ιTensorObj S.X₁ K p q n h
      s := mapBifunctorDesc fun p q h ↦ ((σ p).s ▷ K.X q) ≫ ιTensorObj S.X₂ K p q n h
      f_r := by
        refine mapBifunctor.hom_ext fun p q h ↦ ?_
        have := (σ p).f_r
        dsimp at this ⊢
        simp [← comp_whiskerRight_assoc, this]
      s_g := by
        refine mapBifunctor.hom_ext fun p q h ↦ ?_
        have := (σ p).s_g
        dsimp at this ⊢
        simp [← comp_whiskerRight_assoc, this]
      id := by
        refine mapBifunctor.hom_ext fun p q h ↦ ?_
        simpa using congrArg (fun φ ↦ φ ▷ K.X q ≫ ιTensorObj S.X₂ K p q n h) (σ p).id }

end TensorRight

section Connecting

variable (K : HomologicalComplex C c) {S : ShortComplex (HomologicalComplex C c)}
  [HasTensor K S.X₁] [HasTensor K S.X₂] [HasTensor K S.X₃]
  (hS : S.ShortExact) (hKS : (tensorLeftShortComplex K S).ShortExact)
  {p q q' : I} (hq : c.Rel q q') {n n' : I} (h : p + q = n) (h' : p + q' = n')

variable [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (S.X₃.cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (S.X₃.X (c.prev q)))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (S.X₁.cycles q'))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (S.X₁.X (c.prev q')))]
  [(tensorLeft (K.cycles p)).PreservesEpimorphisms]

end Connecting

section ConnectingRight

variable (K : HomologicalComplex C c) {S : ShortComplex (HomologicalComplex C c)}
  [HasTensor S.X₁ K] [HasTensor S.X₂ K] [HasTensor S.X₃ K]
  (hS : S.ShortExact) (hSK : (tensorRightShortComplex K S).ShortExact)
  {p p' q : I} (hp : c.Rel p p') {n n' : I} (h : p + q = n) (h' : p' + q = n')

variable [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (S.X₃.homology p))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (S.X₁.homology p'))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (K.cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (K.X (c.prev q)))]

end ConnectingRight

end HomologicalComplex
