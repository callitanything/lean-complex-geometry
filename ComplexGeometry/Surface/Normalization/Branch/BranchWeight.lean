module

public import ComplexGeometry.Surface.Normalization.Branch.BranchSum
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
import ComplexGeometry.Surface.Resolution.SingularSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# The branch multiplicity away from and above exceptional centers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle PointBlowup Module
universe u

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
  {s : L.sections} {t : K.sections} {m : List ℕ} {p : Y → X}

namespace IsStrictTransformSequence

theorem finite_change_multiplicity (h : IsStrictTransformSequence s t m p) :
    ∃ D : Set X, D.Finite ∧ ∀ y, p y ∉ D →
      K.multiplicityAt t y = L.multiplicityAt s (p y) := by
  induction h with
  | refl => exact ⟨∅,finite_empty,fun _ _ ↦ rfl⟩
  | @cons X Y _ _ _ _ _ _ _ _ _ _ L K s t m e a ha q k ih =>
    obtain ⟨D,hD,he⟩ := ih
    refine ⟨insert a (blowdown e a '' D),(hD.image _).insert _,?_⟩
    intro y hy
    exact (he y (fun h ↦ hy (Or.inr ⟨q y,h,rfl⟩))).trans
      (multiplicityAt_strictTransform_of_ne e a _ ha (fun h ↦ hy (Or.inl h)))

theorem finite_nonsmooth_of_smooth (h : IsStrictTransformSequence s t m p)
    (ht : IsSmoothHypersurface ℂ E {y | t.val y = 0}) :
    {x | ¬ HasSmoothSupportAt s x}.Finite := by
  induction h with
  | refl =>
    exact finite_empty.subset fun x hx ↦ (hx (ht.slice x)).elim
  | @cons X Y _ _ _ _ _ _ _ _ _ _ L K s t m e a ha q k ih =>
    refine (((ih ht).image (blowdown e a)).insert a).subset ?_
    intro x hx
    by_cases he : x = a
    · exact Or.inl he
    exact Or.inr ⟨lift e a x,mt (smoothSupportAt_lift_iff e a _ ha he).mp hx,rfl⟩

end IsStrictTransformSequence

namespace CurveResolution

variable (R : CurveResolution s)

theorem weight_off_finite :
    ∃ D : Set X, D.Finite ∧ ∀ b : R.Curve, R.normalization b ∉ D →
      (R.weight b : ℕ∞) = L.multiplicityAt s (R.normalization b) := by
  obtain ⟨D,hD,he⟩ := R.sequence.finite_change_multiplicity
  exact ⟨D,hD,fun b hb ↦ (R.weight_eq b).trans (he _ hb)⟩

theorem weight_eq_of_finite {D : Set X} (hd : D.Finite) (n : ℕ)
    (h : ∀ x, x ∉ D → s.val x = 0 → L.multiplicityAt s x = n)
    (b : R.Curve) : R.weight b = n := by
  obtain ⟨A,hA,ha⟩ := R.weight_off_finite
  have hf := R.isCurveNormalization.preimage_finite (hd.union hA)
  have ho := (hf.sdiff (t := {b})).isClosed.isOpen_compl
  have hb : b ∈ (R.normalization ⁻¹' (D ∪ A) \ {b})ᶜ := fun h ↦ h.2 rfl
  have : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have hev : ∀ᶠ c in 𝓝[≠] b, c ∈ (R.normalization ⁻¹' (D ∪ A) \ {b})ᶜ :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb)
  obtain ⟨c,hc,hc',he⟩ := (hev.and
      ((show ∀ᶠ c in 𝓝[≠] b, c ≠ b from self_mem_nhdsWithin).and
        ((R.isLocallyConstant_weight.eventually_eq b).filter_mono nhdsWithin_le_nhds))).exists
  have hn : R.normalization c ∉ D ∪ A := fun hm ↦ hc ⟨hm,hc'⟩
  rw [← he,← Nat.cast_inj (R := ℕ∞),ha c (fun hm ↦ hn (Or.inr hm))]
  exact h _ (fun hm ↦ hn (Or.inl hm)) (R.isCurveNormalization.mem c)

include R in
theorem finite_nonsmooth : {x | ¬ HasSmoothSupportAt s x}.Finite :=
  R.sequence.finite_nonsmooth_of_smooth R.smooth

theorem weight_eq_one_of_smooth
    (hs : ∀ x, s.val x = 0 → HasSmoothSupportAt s x → L.multiplicityAt s x = 1)
    (b : R.Curve) : R.weight b = 1 := by
  apply R.weight_eq_of_finite R.finite_nonsmooth
  intro x hx hz
  simpa only [Nat.cast_one] using hs x hz (of_not_not hx)

theorem localIntersection_eq_sum_of_smooth [CompactSpace X]
    (hs : ∀ x, s.val x = 0 → HasSmoothSupportAt s x → L.multiplicityAt s x = 1)
    {ν : Type*} {A : LineCocycle E X ν} {v : A.sections} (hf : (commonZeros s v).Finite) (x : X) :
    localIntersection s v x =
      ∑ b ∈ (R.isCurveNormalization.finite x).toFinset,
        (R.isCurveNormalization.branchOrder v b).toNat := by
  rw [R.localIntersection_eq_sum hf]
  simp only [R.weight_eq_one_of_smooth hs,one_mul]

end CurveResolution

end ComplexGeometry
