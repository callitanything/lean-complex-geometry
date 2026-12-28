module

public import ComplexGeometry.Topology.Cohomology.Evaluation.RelativeEvaluation
public import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Restriction to a local pair for evaluation of a singular cocycle

The smaller pair consists of a subspace and its intersection with the
second subspace. The evaluation formula requires only equality of the
two relative homology classes in the ambient pair.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

variable {X : Type} [TopologicalSpace X] (D V : Set X)

/-- Singular simplicial pair of a space with a subspace. -/
abbrev subsetPair : SSetPair.{0} :=
  letI : Mono (SmallSingular.subsetInclusion X V) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  SSetPair.of (TopCat.toSSet.map (SmallSingular.subsetInclusion X V))

/-- Inclusion of the pair in `D`, using the inverse image of `V` in `D` as subspace. -/
def subsetPairMap : subsetPair (Subtype.val ⁻¹' V : Set D) ⟶ subsetPair V :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      ⟨V.restrictPreimage (Subtype.val : D → X), continuous_subtypeVal.restrictPreimage⟩))
    (TopCat.toSSet.map (SmallSingular.subsetInclusion X D)) (by
      ext x y
      rfl)

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem evalSingular_of_local_coboundary
    (z : SC (G := G) (singularSet X) (n+1))
    (hz : ∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ V) → z.val s = 0)
    (w : Cochain (singularSet X) G n)
    (hw : ∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ D) →
      z.val s = differential (singularSet X) G n w s)
    (a : SC (G := G) (singularSet (Subtype.val ⁻¹' V : Set D)) n)
    (ha : ∀ s : (singularSet (Subtype.val ⁻¹' V : Set D)) _⦋n⦌,
      w (((subsetPair (Subtype.val ⁻¹' V : Set D)).hom ≫ (subsetPairMap D V).right).app _ s) =
        a.val s)
    (u : (chains X).homology (n+1))
    (t : ((subsetPair (Subtype.val ⁻¹' V : Set D)).chainComplex integerCoefficients.{0}).homology (n+1))
    (h : (subsetPair V).homologyπ integerCoefficients.{0} (n+1) u =
      SSetPair.homologyMap (subsetPairMap D V) integerCoefficients.{0} (n+1) t) :
    evalSingular X G (n+1) (ordinaryClass (TopCat.of X) G (n+1) z) u =
      simplicialEval a ((subsetPair (Subtype.val ⁻¹' V : Set D)).homologyδ
        integerCoefficients.{0} (n+1) n rfl t) := by
  let P := subsetPair V
  let Q := subsetPair (Subtype.val ⁻¹' V : Set D)
  let k := subsetPairMap D V
  let w' := pullback G k.right n w
  have hz' : pullback G P.hom (n + 1) z.val = 0 := by
    funext s
    apply hz
    intro y
    exact (s.down.hom y).property
  have hw' : differential Q.right G n w' = pullback G k.right (n + 1) z.val := by
    rw [← pullback_differential]
    funext s
    apply (hw _ ?_).symm
    intro y
    exact (s.down.hom y).property
  have ha' : pullback G Q.hom n w' = a.val := by
    funext s
    exact ha s
  rw [evalSingular_ordinaryClass]
  exact simplicialEval_of_boundary k z hz' w' hw' a ha' u t h

end ComplexGeometry.Singular
