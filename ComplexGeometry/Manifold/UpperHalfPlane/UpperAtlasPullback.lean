module

public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod

/-!
# Restricting the height period to a space with another cover
-/

public section

open Function Set Filter
open scoped ContDiff Topology Manifold

namespace ComplexGeometry.UpperAtlas

universe u

theorem isCoverPeriod_comp {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace I] {C : ModelWithCorners ℂ E I}
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace I X] [PathConnectedSpace X]
    [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (D : UpperAtlas C X) (f : C(Y,X)) {q : Z → Y} (hq : IsCoveringMap q) {v : Z → ℝ}
    (hd : ∀ z, ∃ i, f (q z) ∈ D.domain i ∧ ∃ r : ℝ,
      ∀ᶠ y in 𝓝 z, Real.log (D.w i (f (q y))).im = r + v y) :
    IsCoverPeriod hq v (D.logPeriod.comp (FirstHomology.map f)) := by
  intro y z a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  obtain ⟨Γ,hΓ,h₀⟩ := hq.exists_path_lifts γ.toContinuousMap z.val
    (γ.source.trans z.property.symm)
  rw [← ha,AddMonoidHom.comp_apply,hurewicz_map]
  have he : (f ∘ q) ∘ Γ = γ.map f.continuous := by
    funext t
    exact congrArg f (congrFun hΓ t)
  refine (D.evaluate_local (q := f ∘ q) hd (γ.map f.continuous) Γ he).trans ?_
  have h₁ := hq.monodromy_eq_apply_one (e := z) hΓ h₀
  exact congrArg₂ (· - ·) (congrArg v h₁.symm) (congrArg v h₀)

end ComplexGeometry.UpperAtlas
