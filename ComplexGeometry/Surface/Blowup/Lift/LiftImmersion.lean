module

public import ComplexGeometry.Surface.Resolution.Multiplicity.SimpleContact
public import ComplexGeometry.Curve.Point.Section

/-!
# Lifting immersions and embedded curves through a blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [PreconnectedSpace B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)

theorem isEmbedding_curveLift (he : Topology.IsEmbedding f) :
    Topology.IsEmbedding (curveLift e a hf hn) := by
  apply Topology.IsEmbedding.of_comp (contMDiff_curveLift e a hf hn).continuous
    (continuous_blowdown e a)
  rwa [show blowdown e a ∘ curveLift e a hf hn = f from funext (blowdown_curveLift e a hf hn)]

theorem injective_mfderiv_curveLift {b : B} (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b)) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (curveLift e a hf hn) b) := by
  have he : blowdown e a ∘ curveLift e a hf hn = f := funext (blowdown_curveLift e a hf hn)
  rw [← he, mfderiv_comp b ((contMDiff_blowdown e a _).mdifferentiableAt (by simp))
    ((contMDiff_curveLift e a hf hn b).mdifferentiableAt (by simp))] at hd
  exact fun _ _ h ↦ hd (congrArg (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (blowdown e a)
    (curveLift e a hf hn b)) h)

theorem centreOrder_eq_one_iff {b : B} (hb : f b = a) :
    (centreLine e a hf hn).vanishingOrder (centreSection e a hf hn) b = 1 ↔
      Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b) := by
  have h := contact_exceptional_eq_one_iff e a (contMDiff_curveLift e a hf hn)
    ((blowdown_curveLift e a hf hn b).trans hb)
  rwa [show blowdown e a ∘ curveLift e a hf hn = f from funext (blowdown_curveLift e a hf hn)] at h

theorem isPointSection_centreSection (hi : Injective f) {b : B} (hb : f b = a)
    (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b)) :
    IsPointSection (centreSection e a hf hn) b :=
  ⟨(centreOrder_eq_one_iff e a hf hn hb).mpr hd, fun x hx h ↦
    hx (hi (((centreSection_eq_zero e a hf hn x).mp h).trans hb.symm))⟩

theorem centreDivisor_eq_point [T1Space B] (hi : Injective f) {b : B} (hb : f b = a)
    (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b)) :
    centreDivisor e a hf hn = CurveDivisor.point b := by
  let : ConnectedSpace B := { toNonempty := ⟨b⟩ }
  exact (isPointSection_centreSection e a hf hn hi hb hd).zeroDivisor_eq

theorem centreDivisor_eq_zero (h : a ∉ range f) : centreDivisor e a hf hn = 0 := by
  ext b
  by_contra hb
  have hm : b ∈ support (centreDivisor e a hf hn) := hb
  rw [centreDivisor_support] at hm
  exact h ⟨b,hm⟩

end PointBlowup

end ComplexGeometry
