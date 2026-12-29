module

public import ComplexGeometry.Manifold.Meromorphic.GermEquiv

/-!
# Transporting one sheet of a meromorphic function to the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open holomorphicGerms MeromorphicFunction

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]
  {p : M → N}
  (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (u : meromorphicFunctions E M)

/-- Transport the germ at a point of the fibre to the base by inverting
the local pullback. No labelling on a neighbourhood is involved. -/
def sheetGerm {y : N} (x : {x : M // p x = y}) : meromorphicGerms F y := by
  rcases x with ⟨x, rfl⟩
  exact (meromorphicGerms.pullbackEquiv (hp x)).symm (u.val x)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ N] in
@[simp]
theorem pullbackEquiv_sheetGerm (x : M) :
    meromorphicGerms.pullbackEquiv (hp x) (sheetGerm hp u (y := p x) ⟨x, rfl⟩) =
      u.val x :=
  (meromorphicGerms.pullbackEquiv (hp x)).apply_symm_apply _

/-- On a local branch the fractions upstairs can be composed with the
branch. Nonvanishing of the denominator germ follows by pulling back again. -/
theorem representsAt_sheetGerm {y : N} {σ : N → M} {v : ∀ z : N, meromorphicGerms F z}
    {x : {x : M // p x = y}} (hx : x.val = σ y)
    (hv : v y = sheetGerm hp u x) (hσ : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ σ y)
    (hr : p ∘ σ =ᶠ[𝓝 y] id) {f g : M → ℂ} (h : RepresentsAt E u.val f g (σ y)) :
    RepresentsAt F v (f ∘ σ) (g ∘ σ) y := by
  obtain ⟨x, rfl⟩ := x
  change x = σ (p x) at hx
  have hleft : σ ∘ p =ᶠ[𝓝 x] id := by
    have hs : Tendsto (σ ∘ p) (𝓝 x) (𝓝 x) := by
      simpa only [← hx] using hσ.continuousAt.tendsto.comp (hp x).contMDiffAt.continuousAt.tendsto
    have hlocal := (hp x).localInverse_eventuallyEq_left
    filter_upwards [hs.eventually hlocal, hlocal,
      (hp x).contMDiffAt.continuousAt.tendsto.eventually hr] with z hz hz' he
    change (hp x).localInverse (p (σ (p z))) = σ (p z) at hz
    change p (σ (p z)) = p z at he
    rw [he] at hz
    exact hz.symm.trans hz'
  have hf' := h.choose.comp _ hσ
  have hg' := h.choose_spec.choose.comp _ hσ
  rw [← hx] at h
  obtain ⟨hf,hg,hg0,he⟩ := h
  have hf'' : holomorphicGerms.pullback (hp x).contMDiffAt (ofFun hf') = ofFun hf :=
    (ofFun_eq_iff (hf'.comp _ (hp x).contMDiffAt) hf).mpr (hleft.fun_comp f)
  have hg'' : holomorphicGerms.pullback (hp x).contMDiffAt (ofFun hg') = ofFun hg :=
    (ofFun_eq_iff (hg'.comp _ (hp x).contMDiffAt) hg).mpr (hleft.fun_comp g)
  refine ⟨hf', hg', fun h0 ↦ hg0 ?_, ?_⟩
  · rw [← hg'', h0, map_zero]
  · apply (meromorphicGerms.pullbackEquiv (hp x)).injective
    rw [hv, pullbackEquiv_sheetGerm, map_div₀, meromorphicGerms.pullbackEquiv_toFraction,
      meromorphicGerms.pullbackEquiv_toFraction, hf'', hg'', he]

end ComplexGeometry.meromorphicFunctions
