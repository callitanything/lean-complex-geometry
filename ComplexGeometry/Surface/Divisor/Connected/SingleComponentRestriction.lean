module

import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
public import ComplexGeometry.Divisor.LineBundle.DivisorSectionBound
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Multiplicity.MaximalVanishingExistence
import ComplexGeometry.Divisor.Residual.ResidualComponent
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine

/-!
# Restriction to the only component allowed positive degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

/-- The line on the chosen normalization of one component. -/
def componentLine : LineCocycle ℂ (D.normalization C d).Source X :=
  H.frames.pullback (D.normalization C d).holomorphic
    (fun y ↦ component_zero C ((D.normalization C d).mem y))

/-- Restriction to that smooth curve. -/
def componentRestriction : moduleCohomology A 0 →ₗ[ℂ] (D.componentLine C d H).sections :=
  H.frames.pullbackSections (D.normalization C d).holomorphic
    (fun y ↦ component_zero C ((D.normalization C d).mem y))

theorem degree_componentLine : (D.componentLine C d H).degree = D.multidegree d H C := rfl

theorem componentRestriction_apply (u : moduleCohomology A 0) (y : (D.normalization C d).Source) :
    (D.componentRestriction C d H u).val y =
      H.frames.evaluate (component_zero C ((D.normalization C d).mem y)) u := rfl

namespace IsNumericallyConnected

variable (hn : D.IsNumericallyConnected d) (hw : D.weight C = 1)
  (hnp : ∀ j, j ≠ C → D.multidegree d H j ≤ 0)

include hn hw hnp

theorem exists_nonzero_on_component {μ : Type} {J : LineCocycle E X μ}
    {t : J.sections} {f : J.Hom L} (h : IsMaximalVanishing s u t f) (hu : u ≠ 0) :
    ∃ x ∈ C.val, t.val x ≠ 0 := by
  by_contra! ht
  obtain ⟨x,hx⟩ := C.property.1.1.nonempty
  have hf := h.vanishes.exists_zero_residual H hu h.factor
  have hpos := hn.2 t f h.factor ⟨x,ht x hx⟩ hf
  have hle := (D.residual h.factor).degree_nonpos d J fun j ↦
    (D.residual_degree_le d H h j).trans (hnp _ (D.excludes_residualComponent C h.factor hw ht j))
  exact Int.not_lt.mpr hle hpos

theorem injective_componentRestriction :
    Injective (D.componentRestriction C d H) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  by_contra hne
  obtain ⟨μ,J,t,f,h⟩ := exists_isMaximalVanishing D.dense D.compact v
  obtain ⟨x,hx,ht⟩ := exists_nonzero_on_component D C d H hn hw hnp h hne
  have hf := (D.subset_or_subset_of_factor C h.factor).resolve_left (fun h ↦ ht (h x hx))
  let Y := D.normalization C d
  have hfy (y : Y.Source) := hf _ (Y.mem y)
  have hr := h.residualHom_ne_zero H.frames D.dense (D.component C).isReduced_reducedSection
    C.property.1.1.nonempty Y.holomorphic Y.isNormalization.range_eq hfy
  have he := h.vanishes.residualHom_mapSections H.frames h.factor D.dense Y.holomorphic hfy
  have hz : J.pullbackSections Y.holomorphic t = 0 := Hom.mapSections_injective hr
    (he.trans (hv.trans (map_zero _).symm))
  obtain ⟨y,rfl⟩ := Y.isNormalization.exists_point hx
  exact ht (congrFun (congrArg Subtype.val hz) y)

end IsNumericallyConnected

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
