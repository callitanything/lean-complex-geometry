module

public import ComplexGeometry.LineBundle.Continuous.ContinuousCocycle
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Continuous frames and changes of holomorphic presentation

A frame is encoded by its coefficient in the preferred chart at each
point. Only its coefficients in fixed charts have to be continuous.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- Topological triviality of the underlying complex line. -/
def IsContinuouslyTrivial : Prop :=
  ∃ s : M → ℂ, (∀ x, s x ≠ 0) ∧ ∀ i, ContinuousOn (L.coeff s i) (L.domain i)

variable {L K}

theorem IsTrivial.isContinuouslyTrivial (h : L.IsTrivial) : L.IsContinuouslyTrivial := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.val,hs,fun i ↦ ((L.mem_sections_iff.mp s.property) i).continuousOn⟩

theorem IsContinuouslyTrivial.gaugeRelated (h : (L.homLine K).IsContinuouslyTrivial) :
    GaugeRelated L.continuousCocycle K.continuousCocycle := by
  obtain ⟨s,hn,hs⟩ := h
  let H := L.homLine K
  have ht (a : ι × κ) (x : M) (hx : x ∈ H.domain a) : H.coeff s a x ≠ 0 :=
    mt (H.coeff_eq_zero_iff s hx).mp (hn x)
  let D : Change L.continuousCocycle K.continuousCocycle (ι × κ) :=
    { W a := H.domain a
      opened a := (H.domain a).isOpen
      cover x := ⟨_,H.mem_domain x⟩
      l := Prod.fst
      r := Prod.snd
      left := fun _ _ h ↦ h.1
      right := fun _ _ h ↦ h.2
      ψ a := asUnit ∘ H.coeff s a
      cont a := continuousOn_asUnit (hs a) (ht a) }
  apply gauge_of_change D
  apply D.compatible_iff.mpr
  intro a b x ha hb
  change x ∈ H.domain a at ha
  change x ∈ H.domain b at hb
  apply Units.ext
  change ((asUnit _ * L.continuousCocycle.transition a.1 b.1 x : ℂˣ)).val =
    (K.continuousCocycle.transition a.2 b.2 x * asUnit _).val
  rw [Units.val_mul,Units.val_mul,asUnit_val (ht a x ha),asUnit_val (ht b x hb),
    L.continuousCocycle_val ha.1 hb.1,K.continuousCocycle_val ha.2 hb.2,H.coeff_change s hb ha]
  have hne := L.factor_ne_zero hb.1 ha.1
  change ((L.factor b.1 a.1 x ^ (-1 : ℤ) * K.factor b.2 a.2 x) * H.coeff s b x) *
    L.factor b.1 a.1 x = _
  rw [zpow_neg,zpow_one]
  field_simp

theorem Iso.gaugeRelated (e : L.Iso K) :
    GaugeRelated L.continuousCocycle K.continuousCocycle :=
  IsContinuouslyTrivial.gaugeRelated
    (IsTrivial.isContinuouslyTrivial (L := L.homLine K) ⟨e.hom,e.ne_zero⟩)

end LineCocycle

end ComplexGeometry
