module

import ComplexGeometry.Surface.Ruled.SectionDivisor
import ComplexGeometry.Curve.Degree.SimpleZerosDegree
import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Divisor.DefiningSection.Basic

/-!
# Restriction of a horizontal section to a fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsDefiningSection

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {p : M → B} {σ : B → M}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hr : LeftInverse p σ)
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (hs : IsDefiningSection s (range σ)) (d : finrank ℂ E = 2)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  {i : Y → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (he : Injective i) (hd : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i y))
  {b : B} (hf : range i = p ⁻¹' {b})

include hp hσ hr hs d hi he hd hf

theorem isPointSection_on_fiber {z : Y} (hz : i z = σ b) :
    IsPointSection (L.pullbackSections hi s) z := by
  have hc (y : Y) : p (i y) = b := hf.le (mem_range_self y)
  constructor
  · have hzero : (L.pullbackSections hi s).val z = 0 :=
      (hs.zero_iff _).mpr ⟨b,hz.symm⟩
    rw [vanishingOrder_one_iff_differential hzero,sectionDifferential_pullback]
    intro h
    have hcomp := mfderiv_comp z ((hp _).mdifferentiableAt (by simp))
      ((hi _).mdifferentiableAt (by simp))
    rw [show p ∘ i = fun _ ↦ b from funext hc,mfderiv_const] at hcomp
    have hz' : modelDifferential E ℂ p (i z) (modelDifferential ℂ E i z 1) = 0 :=
      DFunLike.congr_fun hcomp.symm (1 : ℂ)
    have hb := (hs.bijective_pair_section hp hσ hr d b).injective
    rw [← hz] at hb
    have ht : modelDifferential ℂ E i z 1 = 0 := hb (by
      rw [map_zero]
      exact Prod.ext hz' h)
    exact one_ne_zero ((show Injective (modelDifferential ℂ E i z) from hd z)
      (ht.trans (map_zero _).symm))
  intro y hy hy'
  obtain ⟨a,ha⟩ := (hs.zero_iff (i y)).mp hy'
  have hab : a = b := (hr a).symm.trans ((congrArg p ha).trans (hc y))
  exact hy (he (ha.symm.trans ((congrArg σ hab).trans hz.symm)))

theorem degree_pullback_fiber [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] :
    (L.pullback hi).degree = 1 := by
  have hv : σ b ∈ range i := by rw [hf]; exact hr b
  obtain ⟨z,hz⟩ := hv
  exact (hs.isPointSection_on_fiber hp hσ hr d hi he hd hf hz).degree_eq_one

end ComplexGeometry.LineCocycle.IsDefiningSection
