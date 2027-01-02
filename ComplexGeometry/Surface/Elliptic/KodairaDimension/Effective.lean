module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Surface.Elliptic.KodairaDimension.SectionPeriod
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Nonzero effective pluricanonical divisors on elliptic surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

include hc hg hm

theorem kodairaDimension_cases_of_elliptic :
    kodairaDimension E X = ⊥ ∨ kodairaDimension E X = 0 ∨ kodairaDimension E X = 1 := by
  have hs := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hd hc.nonempty
  rw [kodairaDimension_of_elliptic hp e c hd hc hg hm hs]
  split_ifs <;> simp

theorem kodairaDimension_le_one_of_elliptic :
    kodairaDimension E X ≤ 1 := by
  rcases kodairaDimension_cases_of_elliptic hp e c hd hc hg hm with h|h|h
  all_goals simp [h]

/-- A nonzero effective pluricanonical divisor forces dimension one.
The vanishing point excludes torsion, and the nonzero section excludes
negative Kodaira dimension. -/
theorem kodairaDimension_eq_one_of_elliptic_vanishing {k : ℕ} (hk : 0 < k)
    {f : X → ℂ} (hf : f ∈ canonicalPower E X (k : ℤ)) (hne : f ≠ 0)
    {x : X} (hx : f x = 0) : kodairaDimension E X = 1 := by
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  rcases kodairaDimension_cases_of_elliptic hp e c hd hc hg hm with h|h|h
  · have ht := (kodairaDimension_eq_bot_iff E X).mp h k hk
    exact (((plurigenus_pos_iff E X k).mpr ⟨f,hf,hne⟩).ne' ht).elim
  · have ho := (isTorsion_canonicalLine_iff E X).mp
      ((kodairaDimension_eq_zero_iff_elliptic hp e c hd hc hg hm).mp h)
    have ht := (mem_trivialDegrees_iff_order_dvd E X _).mpr (dvd_refl (canonicalOrder E X : ℤ))
    exact (nowhere_zero_of_torsion ho ht hf hne x hx).elim
  · exact h

omit hc hg hm [PreconnectedSpace X] in
/-- Every pluricanonical section in positive degree has a
zero if the Kodaira dimension is one. -/
theorem exists_zero_of_kodairaDimension_one [ConnectedSpace X] (h : kodairaDimension E X = 1)
    {k : ℕ} (hk : 0 < k) {f : X → ℂ} (hf : f ∈ canonicalPower E X (k : ℤ)) :
    ∃ x, f x = 0 := by
  by_contra! hn
  have hz := kodairaDimension_eq_zero_of_torsion E X hk
    (mem_trivialDegrees_iff.mpr ⟨f,hf,hn⟩)
  exact one_ne_zero (h.symm.trans hz)

theorem kodairaDimension_eq_one_iff_elliptic_vanishing :
    kodairaDimension E X = 1 ↔
      ∃ k : ℕ, 0 < k ∧ ∃ f ∈ canonicalPower E X (k : ℤ), f ≠ 0 ∧ ∃ x, f x = 0 := by
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  constructor
  · intro h
    obtain ⟨k,hk,hp'⟩ := (kodairaDimension_pos_iff E X).mp (by rw [h]; simp)
    obtain ⟨f,hf,hne⟩ := (plurigenus_pos_iff E X k).mp (zero_lt_one.trans hp')
    exact ⟨k,hk,f,hf,hne,exists_zero_of_kodairaDimension_one h hk hf⟩
  · rintro ⟨k,hk,f,hf,hne,x,hx⟩
    exact kodairaDimension_eq_one_of_elliptic_vanishing hp e c hd hc hg hm hk hf hne hx

end ComplexGeometry
