module

import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic

/-!
# Pointed comparison of two simply connected manifold covers
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {𝕜 E F G H I J X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace H] [TopologicalSpace I]
  [TopologicalSpace J] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace I Y] [TopologicalSpace Z] [ChartedSpace J Z]
  {A : ModelWithCorners 𝕜 E H} {B : ModelWithCorners 𝕜 F I} {C : ModelWithCorners 𝕜 G J}
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

theorem existsUnique_universal_diffeomorph {p : X → Z} {q : Y → Z}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hd : IsLocalDiffeomorph A C ∞ p) (he : IsLocalDiffeomorph B C ∞ q)
    {x : X} {y : Y} (h : p x = q y) :
    ∃! e : X ≃ₘ⟮A, B⟯ Y, e x = y ∧ q ∘ e = p := by
  obtain ⟨f, ⟨hf, hfx, hfq⟩, hfu⟩ := existsUnique_contMDiff_lift hq he hd.contMDiff h.symm
  obtain ⟨g, ⟨hg, hgy, hgp⟩, _⟩ := existsUnique_contMDiff_lift hp hd he.contMDiff h
  have hgf : g ∘ f = id := by
    refine hp.eq_of_comp_eq (hg.continuous.comp hf.continuous) continuous_id ?_ x ?_
    · calc
        p ∘ (g ∘ f) = (p ∘ g) ∘ f := (comp_assoc _ _ _).symm
        _ = q ∘ f := by rw [hgp]
        _ = p := hfq
        _ = p ∘ id := rfl
    · simpa [hfx] using hgy
  have hfg : f ∘ g = id := by
    refine hq.eq_of_comp_eq (hf.continuous.comp hg.continuous) continuous_id ?_ y ?_
    · calc
        q ∘ (f ∘ g) = (q ∘ f) ∘ g := (comp_assoc _ _ _).symm
        _ = p ∘ g := by rw [hfq]
        _ = q := hgp
        _ = q ∘ id := rfl
    · simpa [hgy] using hfx
  let e : X ≃ₘ⟮A, B⟯ Y :=
    { toEquiv := ⟨f, g, fun z => congrFun hgf z, fun z => congrFun hfg z⟩
      contMDiff_toFun := hf
      contMDiff_invFun := hg }
  refine ⟨e, ⟨hfx, hfq⟩, ?_⟩
  intro e' he'
  apply DFunLike.ext
  intro z
  have hh : (e' : X → Y) = f := hfu e' ⟨e'.contMDiff, he'.1, he'.2⟩
  exact congrFun hh z

end ComplexGeometry
