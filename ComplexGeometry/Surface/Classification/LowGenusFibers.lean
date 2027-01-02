module

import ComplexGeometry.Surface.Fibration.Divisor.GeneralTypeGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Classification.PositiveDimension
import ComplexGeometry.Surface.Elliptic.RegularFiber
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Kodaira dimension bounded by a single low genus fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem IsSurfaceOfGeneralType.not_isEllipticSurface (h : IsSurfaceOfGeneralType E M) :
    ¬ IsEllipticSurface E M := by
  have := h.1.compact
  have := h.1.connected
  have := h.1.hausdorff
  rintro ⟨_,B,t,c,a,hT,hK,hC,hN,p,hp⟩
  obtain ⟨b⟩ := hp.nonempty
  have hi := h.two_le_arithmeticGenus_fiber hp.holomorphic hp.surjective b
  rw [hp.arithmeticGenus_eq_one b] at hi
  omega

/-- Relative minimality need not be imposed on the elliptic fibration. -/
theorem IsEllipticSurface.kodairaDimension_le_one (h : IsEllipticSurface E M) :
    kodairaDimension E M ≤ 1 := by
  by_contra! hn
  rcases h.1.classification_of_kodairaDimension_pos (zero_lt_one.trans hn) with hp | hg
  · exact hn.ne hp.2.symm
  · exact hg.not_isEllipticSurface h

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)

include hs

omit [T2Space B] in
theorem kodairaDimension_eq_bot_of_arithmeticGenus_fiber_nonpos (d : finrank ℂ E = 2)
    (hg : arithmeticGenus (fiberDivisorSection hp b) ≤ 0) : kodairaDimension E M = ⊥ := by
  by_contra hn
  exact (arithmeticGenus_fiber_pos_of_kodairaDimension_ne_bot hp hs b d hn).not_ge hg

theorem kodairaDimension_eq_bot_of_genus_zero_fiber (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularFiberAtlas e hp b hd).genus = 0) :
    kodairaDimension E M = ⊥ := by
  have := hs.connectedSpace hp.continuous
  apply kodairaDimension_eq_bot_of_arithmeticGenus_fiber_nonpos hp hs b
    (by rw [e.finrank_eq,finrank_prod]; simp)
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd hc,hg]
  exact le_rfl

end ComplexGeometry
