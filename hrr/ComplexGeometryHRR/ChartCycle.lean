/-
The local construction is adapted from
AtiyahSinger/Geometry/TangentHomologicalOrientation.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Use any atlas with positive transition
derivatives at the preferred centers, in particular a complex atlas.
-/
module

public import AtiyahSinger.Geometry.TangentHomologicalOrientation

@[expose] public section

noncomputable section
namespace IndexInterop

open AtiyahSinger Bundle CategoryTheory Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]

local notation "W" => EuclideanSpace ℝ (Fin m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A positive chart change preserves the translated simplex. This fixes
the local generators separately on every component, including points. -/
theorem existsUnique_chart_positivity
    (hder : ∀ (x q : X), x ∈ (chartAt W q).source →
      ∃ L : W ≃L[ℝ] W, HasFDerivAt (fun v ↦ chartAt W q ((chartAt W x).symm v))
        L.toContinuousLinearMap (chartAt W x x) ∧ 0 < LinearMap.det L.toLinearMap) :
    ∃! O : HomologicalOrientation m X,
      ∀ (q z : X) (hz : z ∈ (chartAt W q).source),
        localHomologyChartEquiv (chartAt W q) z hz m (O.localGenerator z 1) =
          euclideanLocalOrientationCycle m (chartAt W q z) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let γ := realOrientationCycle b b.orientation
  let z (x : X) := (localHomologyChartEquiv (chartAt W x) x
    (mem_chart_source W x) m).symm
      (euclideanLocalOrientationCycle m (chartAt W x x))
  -- The actual positive derivative map fixes the original signed simplex at zero.
  have hnorm (q x : X) (hx : x ∈ (chartAt W q).source) :
      localHomologyChartEquiv (chartAt W q) x hx m (z x) =
        euclideanLocalOrientationCycle m (chartAt W q x) := by
    obtain ⟨L, hL, hpos⟩ := hder x q hx
    have h := localHomologyChartEquiv_transition_derivative (chartAt W x)
      (chartAt W q) x (mem_chart_source W x) hx L hL m
    rw [relativeSingularHomologyMap_eq_id_of_det_pos ℤ b L hpos m,
      Category.id_comp] at h
    exact congrArg (fun F ↦ F γ) h
  -- Each transported simplex remains primitive in the original integral local homology group.
  have hgen (x : X) : Function.Bijective (LinearMap.toSpanSingleton ℤ _ (z x)) := by
    let a := chartAt W x x
    let t : C(W, W) := ⟨fun v ↦ a + v, continuous_const.add continuous_id⟩
    let s : C(W, W) := ⟨fun v ↦ v - a, continuous_id.sub continuous_const⟩
    have ht : Set.MapsTo t {v : W | v ≠ 0} ({a}ᶜ : Set W) :=
      fun _ hv h ↦ hv (add_left_cancel (h.trans (add_zero a).symm))
    have hs : Set.MapsTo s ({a}ᶜ : Set W) {v : W | v ≠ 0} :=
      fun _ hv h ↦ hv (sub_eq_zero.mp h)
    let T := relativeSingularHomologyMap ℤ t ht m
    let : IsIso T := isIso_relativeSingularHomologyMap_of_inverse ℤ t s ht hs
      (by apply ContinuousMap.ext; intro v; dsimp [t, s]; abel)
      (by apply ContinuousMap.ext; intro v; dsimp [t, s]; abel) m
    let C := localHomologyChartEquiv (chartAt W x) x (mem_chart_source W x) m
    have h := C.symm.bijective.comp
      (((ConcreteCategory.isIso_iff_bijective T).mp inferInstance).comp
        (realOrientationCycle_is_generator b b.orientation))
    convert h using 1
    funext k
    change (relativeSingularHomology ℤ ({x}ᶜ : Set X) m).isModule.smul
      k (C.symm (T γ)) = C.symm (T (k • γ))
    rw [int_smul_eq_zsmul, map_zsmul, map_zsmul]
  have hlocal (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ hUe : U ⊆ (chartAt W x).source,
      ∃ c : relativeSingularHomology ℤ {v : W | v ≠ 0} m,
        ∀ y (hy : y ∈ U),
          relativeSingularHomologyMap ℤ
            (⟨fun v : W ↦ chartAt W x y + v,
              continuous_const.add continuous_id⟩ : C(W, W))
            (A := {v : W | v ≠ 0}) (B := ({chartAt W x y}ᶜ : Set W))
            (fun _ hv h ↦ hv (add_left_cancel
              (h.trans (add_zero (chartAt W x y)).symm))) m c =
            localHomologyChartEquiv (chartAt W x) y (hUe hy) m (z y) := by
    exact ⟨(chartAt W x).source, (chartAt W x).open_source, mem_chart_source W x,
      Set.Subset.rfl, γ, fun y hy ↦ (hnorm x y hy).symm⟩
  -- The common chart classes construct local compatibility; normalization then gives uniqueness.
  obtain ⟨O, hO, hUnique⟩ := existsUnique_homologicalOrientation_of_chart_transport z hgen hlocal
  refine ⟨O, ?_, ?_⟩
  · intro q x hx
    rw [hO]
    exact hnorm q x hx
  · intro O' hO'
    apply hUnique
    intro x
    apply (localHomologyChartEquiv (chartAt W x) x (mem_chart_source W x) m).injective
    exact (hO' x x (mem_chart_source W x)).trans
      (hnorm x x (mem_chart_source W x)).symm

end IndexInterop
