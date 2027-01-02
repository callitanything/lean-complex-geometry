module

import ComplexGeometry.Divisor.Weight.WeightedFrame
import ComplexGeometry.Divisor.Weight.WeightedValues
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorDivisor
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame

/-!
# Component presentation of the whole-fiber part

Over the given tube the numerator cannot vanish away from the central
fiber. This makes the same tube a chart for the floor divisor.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)
  {b : B}
  {U : Opens B} {J : Type*} [Fintype J] [Nonempty J] {κ : J → Type*}
  {A : ∀ j, LineCocycle E (fiberTube hp.continuous U) (κ j)}
  {s : ∀ j, (A j).sections} {m a : J → ℕ} {t : HolomorphicFunction ℂ U}

omit [T1Space B] in
omit [Nonempty J] in
theorem le_floorDivisor_domain_of_presentations
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (hm : ∀ j, 0 < m j) :
    U ≤ CurveDivisor.domain (floorDivisor ho hc hs h k) b := by
  intro c hcU
  refine ⟨?_, ?_⟩
  · by_cases hcb : c = b
    · simpa only [hcb] using hU hb
    · exact hU hcU
  apply interior_maximal ?_ U.isOpen hcU
  intro d hdU
  by_cases hdb : d = b
  · exact Or.inl hdb
  · right
    obtain ⟨x, hx⟩ := hs d
    have ht0 : t ⟨d, hdU⟩ ≠ 0 := by
      rw [ht]
      exact (curveParameter_eq_zero_iff (hU hdU)).not.mpr hdb
    have hxU : p x ∈ U := hx ▸ hdU
    have hT0 : (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val ⟨x, hxU⟩ ≠ 0 := by
      change t ⟨p x, hxU⟩ ≠ 0
      simpa only [hx] using ht0
    have hu0 : u.val x ≠ 0 := hT.ne_zero_of_ne_zero hu hm hT0
    by_contra hd
    have hpos : (floorDivisor ho hc hs h k d).toNat ≠ 0 := by
      intro hz
      have hv := Int.toNat_of_nonneg (floorDivisor_nonneg ho hc hs h k d)
      rw [hz] at hv
      exact hd hv.symm
    have hz := (hasVerticalOrderAt_floorDivisor ho hc hs h k d).vanish hpos hx
    exact (pow_ne_zero k hu0) hz

omit [Nonempty J] in
omit [T1Space B] in
theorem presents_floorDivisor_pullback
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (hm : ∀ j, 0 < m j) :
    Presents A s (fun j ↦ (floorDivisor ho hc hs h k b).toNat * m j)
      (((CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp).toOpen (fiberTube hp.continuous U)
        ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullbackSections hp
          (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc hs h k)))) := by
  have hU' := le_floorDivisor_domain_of_presentations ho hc hs h k hb hU ht hT hu hm
  obtain ⟨w, hw, he⟩ := CurveDivisor.exists_pullback_frame hp _
    (floorDivisor_nonneg ho hc hs h k) hU' ht
  rw [he]
  exact hT.pow_smul_frame hw _

end ComplexGeometry.LineCocycle
