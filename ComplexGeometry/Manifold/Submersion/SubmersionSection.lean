module

public import ComplexGeometry.Manifold.Submersion.SubmersionChart
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local sections of holomorphic submersions
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E D : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace D B]

variable {p : M → B} {b : B}

open TopologicalSpace

namespace SubmersionChart

variable (C : SubmersionChart F E D p b)

theorem exists_section [IsManifold 𝓘(ℂ, D) ∞ B] {x : M} (hx : x ∈ C.source) :
    ∃ (V : Opens B) (σ : B → M), p x ∈ V ∧ σ (p x) = x ∧
      ContMDiffOn 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ σ V ∧ ∀ y ∈ V, p (σ y) = y := by
  let g : B → F × D := fun y ↦ ((C.coord x).1, chartAt D b y)
  let σ : B → M := fun y ↦ C.coord.invFun (g y)
  have hchart : p x ∈ (chartAt D b).source := C.map_source hx
  have hg : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, F × D) ∞ g (p x) :=
    contMDiffAt_const.prodMk_space (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hchart)
  have hval : g (p x) = C.coord x := by
    apply Prod.ext
    · rfl
    · exact (C.proj x hx).symm
  have ht : g (p x) ∈ C.coord.target := by
    rw [hval]
    exact C.coord.toOpenPartialHomeomorph.map_source (C.subset hx)
  have hσ : σ (p x) = x := by
    change C.coord.invFun (g (p x)) = x
    rw [hval]
    exact C.coord.toOpenPartialHomeomorph.left_inv (C.subset hx)
  have hcont : ContinuousAt σ (p x) := by
    apply (C.coord.contMDiffOn_invFun.contMDiffAt (C.coord.open_target.mem_nhds ht)).continuousAt.comp
    exact hg.continuousAt
  have h₁ : ∀ᶠ y in 𝓝 (p x), g y ∈ C.coord.target :=
    hg.continuousAt.preimage_mem_nhds (C.coord.open_target.mem_nhds ht)
  have h₂ : ∀ᶠ y in 𝓝 (p x), σ y ∈ C.source :=
    hcont.preimage_mem_nhds (by simpa [hσ] using C.open_source.mem_nhds hx)
  have h₃ : ∀ᶠ y in 𝓝 (p x), y ∈ (chartAt D b).source :=
    (chartAt D b).open_source.mem_nhds hchart
  have hnear := h₁.and (h₂.and h₃)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hnear
  refine ⟨⟨V, hVo⟩, σ, hxV, hσ, ?_, ?_⟩
  · intro y hy
    have hy' := hV hy
    have hgy : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, F × D) ∞ g y :=
      contMDiffAt_const.prodMk_space (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hy'.2.2)
    exact ((C.coord.contMDiffOn_invFun.contMDiffAt (C.coord.open_target.mem_nhds hy'.1)).comp y hgy).contMDiffWithinAt
  · intro y hy
    have hy' := hV hy
    have heq := C.proj (σ y) hy'.2.1
    have hr := C.coord.toOpenPartialHomeomorph.right_inv hy'.1
    change C.coord (σ y) = g y at hr
    rw [hr] at heq
    exact (chartAt D b).injOn (C.map_source hy'.2.1) hy'.2.2 heq.symm

end SubmersionChart

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B]
  (e : E ≃ₗ[ℂ] F × D)

include e

theorem exists_local_section_of_surjective_mfderiv {x : M}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    ∃ (V : Opens B) (σ : B → M), p x ∈ V ∧ σ (p x) = x ∧
      ContMDiffOn 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ σ V ∧ ∀ y ∈ V, p (σ y) = y := by
  obtain ⟨C, hx⟩ := exists_submersionChart e hp hd rfl
  exact C.exists_section hx

theorem isOpenMap_of_surjective_mfderiv (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    IsOpenMap p := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ := exists_local_section_of_surjective_mfderiv e hp (hd x)
  have hσcont := (hsm (p x) hxV).contMDiffAt (V.isOpen.mem_nhds hxV)
  have hnear := hσcont.continuousAt.preimage_mem_nhds (by simpa [hσ] using hS.mem_nhds hxS)
  filter_upwards [hnear, V.isOpen.mem_nhds hxV] with y hy hyV
  exact ⟨σ y, hy, hright y hyV⟩

theorem isOpen_setOf_surjective_mfderiv (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) :
    IsOpen {x | Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨C, hxC⟩ := exists_submersionChart e hp hx rfl
  filter_upwards [C.open_source.mem_nhds hxC] with y hy
  obtain ⟨V, σ, hyV, hσ, hsm, hright⟩ := C.exists_section hy
  have hσ' := (hsm (p y) hyV).contMDiffAt (V.isOpen.mem_nhds hyV)
  have hevent : (p ∘ σ) =ᶠ[𝓝 (p y)] id := by
    filter_upwards [V.isOpen.mem_nhds hyV] with z hz
    exact hright z hz
  have hder := hevent.mfderiv_eq (I := 𝓘(ℂ, D)) (I' := 𝓘(ℂ, D))
  rw [mfderiv_id, mfderiv_comp (p y) (by simpa [hσ] using (hp y).mdifferentiableAt (by simp))
    (hσ'.mdifferentiableAt (by simp))] at hder
  rw [hσ] at hder
  intro v
  refine ⟨mfderiv 𝓘(ℂ, D) 𝓘(ℂ, E) σ (p y) v, ?_⟩
  have hh := congrArg (fun L : D →L[ℂ] D ↦ L v) hder
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p y)
    (mfderiv 𝓘(ℂ, D) 𝓘(ℂ, E) σ (p y) v) = v at hh
  exact hh

end ComplexGeometry
