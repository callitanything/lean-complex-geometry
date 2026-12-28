module

public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer

/-!
# Descent of pluricanonical sections through local biholomorphisms

Pullback respects composition and detects regularity on a surjective local
biholomorphism. The descent condition below is equality in one and the same
fibre downstairs, hence involves the Jacobian of each lift. It works in negative
degrees as well.
-/

public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M N P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℂ, E) ∞ P]
  {φ : M → N} {ψ : N → P} {m : ℤ} {x : M}

theorem mapJacobian_comp (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ (φ x)) :
    mapJacobian E (ψ ∘ φ) x (ψ (φ x)) x =
      mapJacobian E ψ (φ x) (ψ (φ x)) (φ x) * mapJacobian E φ x (φ x) x := by
  let A := chartAt E x
  let B := chartAt E (φ x)
  let C := chartAt E (ψ (φ x))
  let F := B ∘ φ ∘ A.symm
  let G := C ∘ ψ ∘ B.symm
  have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ A.symm (A x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (A.map_source (mem_chart_source E x))
  have hb : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ B (φ x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ x))
      (mem_chart_source E (φ x))
  have hb' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ B.symm (B (φ x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ x))
      (B.map_source (mem_chart_source E (φ x)))
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ C (ψ (φ x)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (ψ (φ x)))
      (mem_chart_source E (ψ (φ x)))
  have hF : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ F (A x) :=
    (hb.comp x hφ).comp_of_eq ha (A.left_inv (mem_chart_source E x))
  have he : F (A x) = B (φ x) := by simp [F, A.left_inv (mem_chart_source E x)]
  have hG : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ G (F (A x)) := by
    rw [he]
    exact (hc.comp (φ x) hψ).comp_of_eq hb' (B.left_inv (mem_chart_source E (φ x)))
  have hloc : C ∘ (ψ ∘ φ) ∘ A.symm =ᶠ[𝓝 (A x)] G ∘ F := by
    have hm : φ (A.symm (A x)) ∈ B.source := by
      rw [A.left_inv (mem_chart_source E x)]
      exact mem_chart_source E (φ x)
    have hcont := hφ.continuousAt.comp_of_eq ha.continuousAt (A.left_inv (mem_chart_source E x))
    filter_upwards [hcont.preimage_mem_nhds (B.open_source.mem_nhds hm)] with z hz
    exact (congrArg (C ∘ ψ) (B.left_inv hz)).symm
  unfold mapJacobian
  change jacobian (C ∘ (ψ ∘ φ) ∘ A.symm) (A x) = jacobian G (B (φ x)) * jacobian F (A x)
  rw [show jacobian (C ∘ (ψ ∘ φ) ∘ A.symm) (A x) = jacobian (G ∘ F) (A x) by
    unfold jacobian; rw [hloc.fderiv_eq]]
  rw [jacobian_comp (hG.mdifferentiableAt (by simp)).differentiableAt
    (hF.mdifferentiableAt (by simp)).differentiableAt, he]

theorem powerPullback_comp (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (hψ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ) (m : ℤ) (f : P → ℂ) :
    powerPullback E (ψ ∘ φ) m f = powerPullback E φ m (powerPullback E ψ m f) := by
  funext x
  simp only [powerPullback, comp_apply, mapJacobian_comp hφ.contMDiffAt hψ.contMDiffAt, mul_zpow]
  ring

variable [FiniteDimensional ℂ E]

theorem powerPullback_mem (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    {f : N → ℂ} (hf : f ∈ canonicalPower E N m) :
    powerPullback E φ m f ∈ canonicalPower E M m := by
  intro p
  simpa using contMDiffOn_powerPullback (S := Set.univ) isOpen_univ
    (fun x ↦ hφ x) ⟨f, hf⟩ p

omit [FiniteDimensional ℂ E] in
theorem mapJacobian_local_id {u : N → N} {y : N}
    (hu : u =ᶠ[𝓝 y] id) : mapJacobian E u y y y = 1 := by
  let A := chartAt E y
  have ha' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ A.symm (A y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
      (A.map_source (mem_chart_source E y))
  have ha := ha'.continuousAt
  have he : A ∘ u ∘ A.symm =ᶠ[𝓝 (A y)] A ∘ A.symm := by
    have hy : A.symm (A y) = y := A.left_inv (mem_chart_source E y)
    filter_upwards [ha.preimage_mem_nhds (hy ▸ hu)] with z hz
    exact congrArg A hz
  have hj : mapJacobian E u y y y = transition E y y y := by
    unfold mapJacobian transition jacobian
    rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rw [he.fderiv_eq]
    simp [A, ContinuousLinearMap.det]
  rw [hj, transition_self (mem_chart_source E y)]

theorem powerPullback_mem_iff (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (hs : Surjective φ) (f : N → ℂ) :
    powerPullback E φ m f ∈ canonicalPower E M m ↔ f ∈ canonicalPower E N m := by
  constructor
  · intro hf p y hy
    obtain ⟨x, rfl⟩ := hs y
    let h := hφ x
    let inv := h.localInverse
    have hinv : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ inv inv.source := by
      intro z
      exact inv.isLocalDiffeomorphAt _ _ _ z.property
    have hreg := contMDiffOn_powerPullback inv.open_source hinv ⟨_, hf⟩ p
    have heq : ∀ z ∈ inv.source, powerPullback E inv m (powerPullback E φ m f) z = f z := by
      intro z hz
      have hright : φ (inv z) = z := h.localInverse_right_inv hz
      have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ inv z := (hinv ⟨z, hz⟩).contMDiffAt
      have hloc : (φ ∘ inv) =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem (inv.open_source.mem_nhds hz) (fun w hw ↦ h.localInverse_right_inv hw)
      have hj := mapJacobian_comp hi (hφ (inv z)).contMDiffAt
      have hone := mapJacobian_local_id (E := E) hloc
      rw [hright] at hj
      rw [hj] at hone
      simp only [powerPullback, hright]
      rw [← mul_assoc, ← mul_zpow, mul_comm (mapJacobian E inv z (inv z) z), hone, one_zpow, one_mul]
    have hn : (chartAt E p).source ∩ inv.source ∈ 𝓝 (φ x) :=
      Filter.inter_mem ((chartAt E p).open_source.mem_nhds hy) (inv.open_source.mem_nhds h.localInverse_mem_source)
    have he : powerCoeff E m (powerPullback E inv m (powerPullback E φ m f)) p =ᶠ[𝓝 (φ x)]
        powerCoeff E m f p := by
      filter_upwards [inv.open_source.mem_nhds h.localInverse_mem_source] with z hz
      simp only [powerCoeff, heq z hz]
    exact ((hreg.contMDiffAt hn).congr_of_eventuallyEq he.symm).contMDiffWithinAt
  · exact powerPullback_mem hφ

omit [FiniteDimensional ℂ E] in
theorem powerPullback_injective (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (hs : Surjective φ) (m : ℤ) : Injective (powerPullback E φ m) := by
  intro f g hfg
  funext y
  obtain ⟨x, rfl⟩ := hs y
  have he := congrFun hfg x
  exact mul_left_cancel₀ (zpow_ne_zero m (mapJacobian_ne_zero (hφ x)
    (mem_chart_source E x) (mem_chart_source E (φ x)))) he

theorem exists_power_descent_iff (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (hs : Surjective φ) {g : M → ℂ} (hg : g ∈ canonicalPower E M m) :
    (∃! f : N → ℂ, f ∈ canonicalPower E N m ∧ powerPullback E φ m f = g) ↔
      ∀ x y : M, φ x = φ y →
        g x / (mapJacobian E φ x (φ x) x ^ m) = g y / (mapJacobian E φ y (φ y) y ^ m) := by
  constructor
  · rintro ⟨f, ⟨hf, hfg⟩, huniq⟩ x y hxy
    have hx : mapJacobian E φ x (φ x) x ^ m ≠ 0 :=
      zpow_ne_zero m (mapJacobian_ne_zero (hφ x) (mem_chart_source E x) (mem_chart_source E (φ x)))
    have hy : mapJacobian E φ y (φ y) y ^ m ≠ 0 :=
      zpow_ne_zero m (mapJacobian_ne_zero (hφ y) (mem_chart_source E y) (mem_chart_source E (φ y)))
    have hx' := congrFun hfg x
    have hy' := congrFun hfg y
    simp only [powerPullback] at hx' hy'
    rw [← hx', ← hy', mul_div_cancel_left₀ _ hx, mul_div_cancel_left₀ _ hy, hxy]
  · intro hd
    classical
    let lift : N → M := fun y ↦ (hs y).choose
    have hlift (y : N) : φ (lift y) = y := (hs y).choose_spec
    let f : N → ℂ := fun y ↦ g (lift y) / mapJacobian E φ (lift y) (φ (lift y)) (lift y) ^ m
    have hfg : powerPullback E φ m f = g := by
      funext x
      have h := hd (lift (φ x)) x (hlift (φ x))
      have hn : mapJacobian E φ x (φ x) x ^ m ≠ 0 :=
        zpow_ne_zero m (mapJacobian_ne_zero (hφ x) (mem_chart_source E x) (mem_chart_source E (φ x)))
      change mapJacobian E φ x (φ x) x ^ m *
        (g (lift (φ x)) / mapJacobian E φ (lift (φ x)) (φ (lift (φ x))) (lift (φ x)) ^ m) = g x
      rw [h, mul_div_cancel₀ _ hn]
    have hf : f ∈ canonicalPower E N m := (powerPullback_mem_iff hφ hs f).mp (hfg ▸ hg)
    refine ⟨f, ⟨hf, hfg⟩, ?_⟩
    intro f' hf'
    exact powerPullback_injective hφ hs m (hf'.2.trans hfg.symm)

end ComplexGeometry
