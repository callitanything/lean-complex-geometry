module

import ComplexGeometry.Fibration.DirectImage.Iso
import ComplexGeometry.Fibration.Evaluation.EvaluationFrame
import ComplexGeometry.Fibration.Tube.Section.VerticalTubeMap
public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
import ComplexGeometry.Fibration.Tube.Section.TubeMap

/-!
# An evaluation multiplier of order zero gives a direct image line
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}

variable {a : (A.pullback hp).Hom K} (ha : ∀ b, HasVerticalOrderAt hp a b 0)

include ho hs hpr hconn ha

theorem bijective_mapOn_of_vertical_order_zero (U : Opens B) :
    Bijective (a.mapOn (fiberTube hp.continuous U)) := by
  apply a.bijective_mapOn_tube_of_basis hp.continuous
  intro W b hb
  let V : Opens B := W ⊓ A.domain (A.indexAt b)
  have hbV : b ∈ V := ⟨hb, A.mem_domain b⟩
  obtain ⟨T, hbT, hTV, t, ht, htval, w, hw, hres⟩ := (ha b).exists_on ho hbV
  refine ⟨T, hbT, hTV.trans inf_le_left, ?_⟩
  let R := A.pullback hp
  have hR : fiberTube hp.continuous T ≤ R.domain (A.indexAt b) := by
    intro x hx
    exact (hTV hx).2
  have htriv : (R.restrict (fiberTube hp.continuous T)).IsTrivial :=
    ⟨R.localFrame hR, R.localFrame_ne_zero hR⟩
  let aT := a.pullback (contMDiff_subtypeVal (U := fiberTube hp.continuous T))
  have he : ((R.homLine K).toOpen (fiberTube hp.continuous T) a) = w := by
    simpa only [pow_zero, one_smul] using hw
  have hgen := bijective_smul_residual_on_tube (L := R.homLine K) hp ho hs hpr hconn ht hres
  rw [← he] at hgen
  have hh : Bijective aT.mapSections := aT.bijective_mapSections_of_generator htriv hgen
  exact hh

theorem isIso_directMap_of_vertical_order_zero : IsIso (directMap hp a) := by
  exact isIso_directMap_of_tubes hp ho hs hpr hconn a
    (bijective_mapOn_of_vertical_order_zero hp ho hs hpr hconn ha)

end ComplexGeometry.LineCocycle
