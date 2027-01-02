module

import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing

/-!
# Propagation of nonvanishing to singular fibers of a proper map
-/

public section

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
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (hp : IsProperMap p) (h : HasProductBasis p U)
  (hd : Dense (U : Set B)) [PreconnectedSpace U]

include hp h hd

/-- If the section is detected on a connected dense open set of product
charts, it has a nonzero value at every point of the base. -/
theorem constantValue_ne_zero (s : S (constantImage p P 1).obj ⊤)
    (hn : ∃ a : U, constantValue p J hp a.val (U := ⊤) trivial s ≠ 0)
    (b : B) : constantValue p J hp b (U := ⊤) trivial s ≠ 0 := by
  intro hz
  obtain ⟨V, e, hb, hs⟩ := (constantValue_eq_zero_iff p J hp (U := ⊤) (b := b) trivial s).mp hz
  obtain ⟨c, hcV, hcU⟩ := hd.inter_open_nonempty (V : Set B) V.isOpen ⟨b, hb⟩
  have hv : constantValue p J hp c (U := U) hcU (res _ (show U ≤ ⊤ from le_top) s) = 0 := by
    rw [constantValue_res p J hp c (show U ≤ ⊤ from le_top) hcU]
    rw [← constantValue_res p J hp c e hcV s, hs, map_zero]
  have hU : res _ (show U ≤ ⊤ from le_top) s = 0 := by
    apply (injective_constantValue p J hp h ⟨c, hcU⟩)
    simpa only [map_zero] using hv
  obtain ⟨a, ha⟩ := hn
  apply ha
  rw [← constantValue_res p J hp a.val (show U ≤ ⊤ from le_top) a.property s, hU, map_zero]

end DirectImage

end ComplexGeometry
