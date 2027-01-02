module

public import ComplexGeometry.Sheaf.Period.Rational.RationalLocalSection
public import ComplexGeometry.Sheaf.Period.Rational.RationalSeparated
public import ComplexGeometry.Sheaf.Period.Rational.RationalParallel
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# Sections of the rational higher direct image and parallel families
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem surjective_rationalFiberValues (h : HasProductBasis p U) :
    Function.Surjective (rationalFiberValues p J U) := by
  classical
  intro c
  choose W e hb s hs using fun b : U ↦ exists_local_section_parallel p J h c b
  have hcover : U ≤ iSup W := by
    intro x hx
    rw [Opens.mem_iSup]
    exact ⟨⟨x, hx⟩, hb ⟨x, hx⟩⟩
  have hcompat : ∀ i j, res _ (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      res _ (inf_le_right : W i ⊓ W j ≤ W j) (s j) := by
    intro i j
    apply injective_rationalFiberValues p J (h.mono (inf_le_left.trans (e i)))
    apply Subtype.ext
    funext a
    change rationalValue p J a (res _ inf_le_left (s i)) =
      rationalValue p J a (res _ inf_le_right (s j))
    rw [rationalValue_res, rationalValue_res]
    exact (hs i ⟨a.val, a.property.1⟩).trans (hs j ⟨a.val, a.property.2⟩).symm
  obtain ⟨z, hz, _⟩ := TopCat.Sheaf.existsUnique_gluing' (constantImage p ℚ 1) W U
    (fun i ↦ homOfLE (e i)) hcover s hcompat
  refine ⟨z, ?_⟩
  apply Subtype.ext
  funext a
  change rationalValue p J a z = c.val a
  have hh := rationalValue_res p J z (e a) ⟨a.val, hb a⟩
  have hza : res _ (e a) z = s a := hz a
  rw [hza] at hh
  exact hh.symm.trans (hs a ⟨a.val, hb a⟩)

/-- Sections of the first derived direct image of the constant rational
sheaf are precisely the parallel degree-one classes on the fibers. -/
def rationalFiberEquiv (h : HasProductBasis p U) :
    S (constantImage p ℚ 1).obj U ≃+ parallelFiberClasses p U 1 :=
  AddEquiv.ofBijective (rationalFiberValues p J U)
    ⟨injective_rationalFiberValues p J h, surjective_rationalFiberValues p J h⟩

theorem rationalFiberEquiv_res (hU : HasProductBasis p U) (hV : HasProductBasis p V)
    (e : V ≤ U) (s : S (constantImage p ℚ 1).obj U) (a : V) :
    (rationalFiberEquiv p J hV (res _ e s)).val a =
      (rationalFiberEquiv p J hU s).val ⟨a.val, e a.property⟩ := by
  exact rationalValue_res p J s e a

end DirectImage

end ComplexGeometry
