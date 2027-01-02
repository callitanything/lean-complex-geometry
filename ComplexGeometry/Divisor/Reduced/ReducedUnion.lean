module

import ComplexGeometry.Surface.Intersection.Equation.IsolatedDivision
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Structure.DivisorSum
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.Divisor.Reduced.ReducedCartier

/-!
# The reduced divisor of a union with isolated intersections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}
variable {T : Set X} {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}

namespace IsReducedEquationAt

open holomorphicGerms

omit [FiniteDimensional ℂ E] in
theorem mul_of_isolated [T1Space X] (d : 2 ≤ finrank ℂ E)
    (hf : IsReducedEquationAt E S f x) (hg : IsReducedEquationAt E T g x)
    (ho : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T → y = x)
    (hn : ∃ᶠ y in 𝓝 x, (f*g) y ≠ 0) : IsReducedEquationAt E (S ∪ T) (f*g) x := by
  refine ⟨hf.regular.mul hg.regular,hn,?_,?_⟩
  · filter_upwards [hf.support,hg.support] with y hy hy'
    rw [mem_union,hy,hy',Pi.mul_apply,mul_eq_zero]
  intro k hk hz
  obtain ⟨a,ha,he⟩ := hf.divides k hk (hz.mono fun _ h hy ↦ h (Or.inl hy))
  obtain ⟨b,hb,he'⟩ := hg.divides k hk (hz.mono fun _ h hy ↦ h (Or.inr hy))
  have hd : ofFun hg.regular ∣ ofFun hf.regular * ofFun ha :=
    ⟨ofFun hb,(ofFun_eq_iff (hf.regular.mul ha) (hg.regular.mul hb)).mpr (he.symm.trans he')⟩
  have hm := dvd_of_dvd_mul_of_isolated d hg.regular hf.regular (by
    filter_upwards [ho,hf.support,hg.support] with y hy h₁ h₂ hy' hz'
    exact hy (h₁.mpr hz') (h₂.mpr hy')) hd
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv,rfl⟩ := exists_rep u
  have he'' := (ofFun_eq_iff ha (hg.regular.mul hv)).mp hu
  refine ⟨v,hv,?_⟩
  filter_upwards [he,he''] with y hy hy'
  simp only [Pi.mul_apply] at hy hy' ⊢
  rw [hy,hy',mul_assoc]

end IsReducedEquationAt

namespace LineCocycle.IsReducedSection

omit [FiniteDimensional ℂ E] in
theorem tensor_of_isolated [T1Space X] (d : 2 ≤ finrank ℂ E)
    (hs : L.IsReducedSection s S) (ht : K.IsReducedSection t T)
    (ho : ∀ x, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T → y = x) :
    (L.tensor K).IsReducedSection (L.tensorSections K s t) (S ∪ T) := by
  rintro ⟨i,j⟩ y hy
  have he : L.coeff s.val i * K.coeff t.val j = (L.tensor K).coeff
      (L.tensorSections K s t).val (i,j) := funext fun z ↦ (L.tensor_coeff_mul K s.val t.val i j z).symm
  apply IsReducedEquationAt.congr _ (EventuallyEq.of_eq he)
  apply (hs i y hy.1).mul_of_isolated d (ht j y hy.2) (ho y)
  rw [he]
  have hd := dense_nonzero_tensorSections hs.dense_nonzero ht.dense_nonzero
  exact ((mem_closure_iff_frequently.mp (hd y)).and_eventually
    ((L.tensor K).domain (i,j) |>.isOpen.mem_nhds hy)).mono fun z hz ↦
      ((L.tensor K).coeff_eq_zero_iff _ hz.2).not.mpr hz.1

omit [FiniteDimensional ℂ E] in
theorem tensor_of_finite [T1Space X] (d : 2 ≤ finrank ℂ E)
    (hs : L.IsReducedSection s S) (ht : K.IsReducedSection t T) (hf : (S ∩ T).Finite) :
    (L.tensor K).IsReducedSection (L.tensorSections K s t) (S ∪ T) := by
  apply hs.tensor_of_isolated d ht
  intro x
  have hv := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  filter_upwards [hv.mem_nhds (show x ∈ ((S ∩ T) \ {x})ᶜ from fun h ↦ h.2 rfl)] with y hy hz ht
  exact of_not_not fun hn ↦ hy ⟨⟨hz,ht⟩,hn⟩

theorem exists_iso (hs : L.IsReducedSection s S) (ht : K.IsReducedSection t S) :
    ∃ e : L.Iso K, e.sectionsEquiv s = t :=
  (hs.dividesSection_iff.mpr (fun y hy ↦ (ht.eq_zero_iff y).mpr hy)).exists_iso
    (ht.dividesSection_iff.mpr (fun y hy ↦ (hs.eq_zero_iff y).mpr hy)) hs.dense_nonzero

end LineCocycle.IsReducedSection

end ComplexGeometry
