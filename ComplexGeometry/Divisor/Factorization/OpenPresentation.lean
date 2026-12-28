module

public import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Presentations on inverse images and restrictions to open sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : J → Type*}
  {L : ∀ j, LineCocycle E X (ι j)} {s : ∀ j, (L j).sections}
  {m : J → ℕ} {A : LineCocycle E X κ} {u : A.sections}

variable [Fintype J]

theorem Presents.pullback {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Y] [ChartedSpace F Y] {p : Y → X}
    (h : Presents L s m u) (hp : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ p) :
    Presents (fun j ↦ (L j).pullback hp) (fun j ↦ (L j).pullbackSections hp (s j)) m
      (A.pullbackSections hp u) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.pullback hp,Subtype.ext (funext fun y ↦ ?_)⟩
  exact congrFun (congrArg Subtype.val he) (p y)

theorem Presents.toOpen (h : Presents L s m u) (U : Opens X) :
    Presents (fun j ↦ (L j).restrict U) (fun j ↦ (L j).toOpen U (s j)) m (A.toOpen U u) :=
  h.pullback (contMDiff_subtypeVal (U := U))

theorem Presents.map_on_open {ν : Type*} {K : LineCocycle E X ν}
    (h : Presents L s m u) (f : A.Hom K) {U : Opens X}
    (hf : ∀ x ∈ U, f.val x ≠ 0) :
    Presents (fun j ↦ (L j).restrict U) (fun j ↦ (L j).toOpen U (s j)) m
      (K.toOpen U (f.mapSections u)) :=
  (h.toOpen U).map_iso (show (A.restrict U).Iso (K.restrict U) from
    ⟨f.pullback contMDiff_subtypeVal,fun y ↦ hf y y.property⟩)

end LineCocycle

end ComplexGeometry
