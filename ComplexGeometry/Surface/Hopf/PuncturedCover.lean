module

public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Analysis.PuncturedSpace.PuncturedCover
import ComplexGeometry.Analysis.PuncturedSpace.SmallLifts
import TauCeti.Analysis.Normed.Module.Connected
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Section.Pullback

/-!
# Plurigenera of Hopf manifolds

On a compact complex manifold of dimension at least two covered
holomorphically by punctured vector space, every positive plurigenus
vanishes. Only the covering property is required. The proof does not
classify the group or assume the existence of a contracting generator.
-/

public section

open Function Set Module Metric
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HasPuncturedCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] (h : HasPuncturedCover E M)

include h in
theorem connectedSpace : ConnectedSpace M := by
  obtain ⟨_, hc, hs, _⟩ := h
  exact hs.connectedSpace hc.continuous

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
  (hd : 2 ≤ finrank ℂ E)

include h hd in
theorem canonicalPower_eq_bot {m : ℕ} (hm : 0 < m) :
    canonicalPower E M (m : ℤ) = ⊥ := by
  obtain ⟨p, hc, hs, hp⟩ := h
  obtain ⟨π, hπ, hsurj, hmk⟩ := exists_punctured_projection hp hs
  rw [← (show (fun v : {v : E // v ≠ 0} ↦ π v.val) = p from funext hmk)] at hc
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨w, r, hr, hb, hl⟩ := exists_small_lifts_of_punctured_cover hc hsurj
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hdiff := differentiableOn_pullbackCoeff (m := m) isOpen_compl_singleton hπ.contMDiffOn hf
  have hz : EqOn (pullbackCoeff π m f) 0 {0}ᶜ := by
    apply eq_zero_of_small_lifts hd hm hdiff hr hb
    intro ε hε
    obtain ⟨A, hA, hmap, he⟩ := hl ε hε
    have hdiffA (x : E) (hx : x ∈ ball w r) : DifferentiableAt ℂ A x := by
      have hn := isOpen_ball.mem_nhds hx
      have ht := contMDiffAt_of_lift (hπ ⟨A x, (hmap hx).2⟩)
        (hπ ⟨x, hb hx⟩).contMDiffAt (hA.continuousAt hn) (he.eventuallyEq_of_mem hn)
      exact (ht.mdifferentiableAt (by simp)).differentiableAt
    refine ⟨A, fun x hx ↦ (hdiffA x hx).differentiableWithinAt, hmap, ?_⟩
    intro x hx
    exact pullbackCoeff_invariant π m f (hdiffA x hx) (hπ ⟨A x, (hmap hx).2⟩).contMDiffAt
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  funext y
  obtain ⟨x, hx, rfl⟩ := hsurj (mem_univ y)
  exact (pullbackCoeff_eq_zero_iff (hπ ⟨x, hx⟩)).mp (hz hx)

include h hd in
theorem kodairaDimension_eq_bot : kodairaDimension E M = ⊥ := by
  have := h.connectedSpace
  apply (kodairaDimension_eq_bot_iff E M).mpr
  exact fun _ hm ↦ (plurigenus_eq_zero_iff E M _).mpr (h.canonicalPower_eq_bot hd hm)

include h hd in
theorem canonicalOrder_eq_zero : canonicalOrder E M = 0 := by
  have := h.connectedSpace
  by_contra hn
  have ht := (mem_trivialDegrees_iff_order_dvd E M (canonicalOrder E M : ℤ)).mpr (dvd_refl _)
  have hk := kodairaDimension_eq_zero_of_torsion E M (Nat.pos_of_ne_zero hn) ht
  exact WithBot.coe_ne_bot (hk.symm.trans (h.kodairaDimension_eq_bot hd))

end ComplexGeometry.HasPuncturedCover
