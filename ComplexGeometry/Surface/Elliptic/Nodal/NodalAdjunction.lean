module

public import ComplexGeometry.Surface.Adjunction.Branch.BranchAdjunctionZeros
public import ComplexGeometry.Surface.Adjunction.Branch.AdjunctionDerivative
public import ComplexGeometry.Curve.Branch.BranchAxes
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Adjunction.Branch.BranchAdjunction
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import ComplexGeometry.Curve.Branch.BranchDirections
public import ComplexGeometry.Surface.Normalization.Branch.DoubleBranches
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Tactic.TypeStar
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Opposite first derivatives of adjunction on the two branches of a node
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

open holomorphicGerms LineCocycle

namespace IsCurveNormalization

variable [FiniteDimensional ℂ E] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

/-- The adjunction map on the normalization of a nodal curve. -/
def nodalAdjunction :
    (canonicalLine ℂ B).Hom (((canonicalLine E X).tensor L).pullback h.holomorphic) :=
  branchAdjunction s (finBasisOfFinrankEq ℂ E d) h.holomorphic
    (fun b ↦ (he (i b)).injective_branch h.holomorphic rfl)
    (fun b ↦ (hr.eq_zero_iff (i b)).mpr (h.mem b))

theorem nodalAdjunction_ne_zero_iff (b : B) :
    (h.nodalAdjunction d hr he).val b ≠ 0 ↔ IsHolomorphicSliceAt ℂ ℂ E S (i b) :=
  branchAdjunction_ne_zero_iff s _ _ _ _ hr b (h.mem b)

theorem nodalAdjunction_eq_zero_of_partner {b c : B} (hc : i c = i b) (hn : c ≠ b) :
    (h.nodalAdjunction d hr he).val b = 0 := by
  by_contra hh
  exact hn (h.unique b ((h.nodalAdjunction_ne_zero_iff d hr he b).mp hh) c hc)

theorem nodalAdjunction_derivatives {b c : B} (hc : i c = i b) (hn : c ≠ b) :
    sectionDifferential (h.nodalAdjunction d hr he) b 1 ≠ 0 ∧
      sectionDifferential (h.nodalAdjunction d hr he) b 1 =
        -sectionDifferential (h.nodalAdjunction d hr he) c 1 := by
  obtain ⟨f,hf⟩ := (he (i b)).exists_branch_coordinate h.holomorphic rfl hc hn.symm
  obtain ⟨g,hg⟩ := (he (i b)).exists_branch_coordinate h.holomorphic hc rfl hn
  have hm := hf.product_zero h.holomorphic hg h.proper.isClosedMap
    (h.fiber_eq_pair_of_ne d he hc.symm hn.symm)
  rw [h.range_eq] at hm
  obtain ⟨u,hu,hfg⟩ := (hr _ _ (L.mem_domain (i b))).divides (f * g)
    (hf.2.2.1.mul hg.2.2.1) hm
  let e := finBasisOfFinrankEq ℂ E d
  have hinj (a : B) : Injective (modelDifferential ℂ E i a) :=
    (he (i a)).injective_branch h.holomorphic rfl
  have hz (a : B) : s.val (i a) = 0 := (hr.eq_zero_iff (i a)).mpr (h.mem a)
  have hb := branchAdjunction_derivative s e h.holomorphic hinj hz hf hg hu hfg
    (h.nodalAdjunction_eq_zero_of_partner d hr he hc hn)
  have hc' := branchAdjunction_derivative s e h.holomorphic hinj hz (b := c) (c := b)
    (f := g) (g := f) (u := u) (hc.symm ▸ hg) (hc.symm ▸ hf) (hc.symm ▸ hu)
    (by rw [hc,mul_comm g]; exact hfg)
    (h.nodalAdjunction_eq_zero_of_partner d hr he hc.symm hn.symm)
  rw [hc,planeArea_swap e (modelDifferential ℂ E i b 1),mul_neg,neg_mul,← mul_neg] at hc'
  have hp := (mul_ne_zero_iff.mp (ne_zero_of_eq_one hb))
  exact ⟨hp.2,mul_left_cancel₀ hp.1 (hb.trans hc'.symm)⟩

theorem nodalAdjunction_partner [T2Space X] {b : B}
    (hb : (h.nodalAdjunction d hr he).val b = 0) :
    ∃! c, i c = i b ∧ c ≠ b :=
  h.existsUnique_partner d he fun hs ↦ (h.nodalAdjunction_ne_zero_iff d hr he b).mpr hs hb

theorem nodalAdjunction_simple [T2Space X] {b : B}
    (hb : (h.nodalAdjunction d hr he).val b = 0) :
    sectionDifferential (h.nodalAdjunction d hr he) b 1 ≠ 0 := by
  obtain ⟨c,⟨hc,hn⟩,_⟩ := h.nodalAdjunction_partner d hr he hb
  exact (h.nodalAdjunction_derivatives d hr he hc hn).1

end IsCurveNormalization

end ComplexGeometry
