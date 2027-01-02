module

import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Algebra.LinearMap.ComplementSurjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic coordinates at regular points

Use fiber coordinates first, and the preferred chart on the base last.
The open set used for the projection identity may be smaller than the
source of the local diffeomorphism.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (F E D : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace D B]

/-- Local normal form of a submersion in the preferred base coordinates. -/
structure SubmersionChart (p : M → B) (b : B) where
  coord : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F × D) M (F × D) ∞
  source : Set M
  open_source : IsOpen source
  subset : source ⊆ coord.source
  map_source : MapsTo p source (chartAt D b).source
  proj : ∀ y ∈ source, (coord y).2 = chartAt D b (p y)

variable {F E D} {p : M → B} {b : B}

theorem SubmersionChart.eq_iff (C : SubmersionChart F E D p b) {y : M} (hy : y ∈ C.source) :
    p y = b ↔ (C.coord y).2 = chartAt D b b := by
  rw [C.proj y hy]
  exact ⟨fun h ↦ congrArg (chartAt D b) h,
    (chartAt D b).injOn (C.map_source hy) (mem_chart_source D b)⟩

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B]
  (e : E ≃ₗ[ℂ] F × D)

include e

theorem exists_local_coordinates {x : M}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    ∃ u : E →L[ℂ] F, IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F × D) ∞
      (fun y ↦ (u (chartAt E x y), chartAt D (p x) (p y))) x := by
  let P : E → D := fun z ↦ chartAt D (p x) (p ((chartAt E x).symm z))
  let z₀ := chartAt E x x
  have htarget : z₀ ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hinv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm z₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) htarget
  have heq : (chartAt E x).symm z₀ = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ (chartAt E x).target ∧
      p ((chartAt E x).symm z) ∈ (chartAt D (p x)).source := by
    have h₁ : ∀ᶠ z in 𝓝 z₀, z ∈ (chartAt E x).target :=
      (chartAt E x).open_target.mem_nhds htarget
    have h₂ : p ((chartAt E x).symm z₀) ∈ (chartAt D (p x)).source := by
      simp [heq]
    exact h₁.and ((hp.continuous.continuousAt.comp hinv.continuousAt).preimage_mem_nhds
      ((chartAt D (p x)).open_source.mem_nhds h₂))
  have hP : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ ∞ P z := by
    filter_upwards [hnear] with z hz
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hz.1
    have h₂ := (hp ((chartAt E x).symm z)).comp z h₁
    have h₃ := (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (p x)) hz.2).comp z h₂
    exact h₃.contDiffAt
  have hsur : Surjective (fderiv ℂ P z₀) := by
    have hm := (hp x).mdifferentiableAt (by simp)
    rw [hm.mfderiv_abuse] at hd
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hd
    change Surjective (fderiv ℂ P z₀) at hd
    exact hd
  obtain ⟨u, hu⟩ := exists_bijective_prod_of_surjective e (fderiv ℂ P z₀) hsur
  let Q : E → F × D := fun z ↦ (u z, P z)
  have hQ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ ∞ Q z := by
    filter_upwards [hP] with z hz
    exact u.contDiff.contDiffAt.prodMk hz
  have hderiv : fderiv ℂ Q z₀ = u.prod (fderiv ℂ P z₀) := by
    exact (u.hasFDerivAt.prodMk ((hP.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hQlocal := isLocalDiffeomorphAt_of_bijective_fderiv hQ (hderiv ▸ hu)
  have hcomp := (isLocalDiffeomorphAt_chartAt (x := x) (mem_chart_source E x)).comp
    𝓘(ℂ, F × D) (F × D) hQlocal
  let φ := hcomp.localInverse.symm
  have hxφ : x ∈ φ.source := hcomp.localInverse_mem_target
  have hnear' : ∀ᶠ y in 𝓝 x, (Q ∘ chartAt E x) y = φ y := by
    have h₁ := φ.open_source.mem_nhds hxφ
    have h₂ := hcomp.contMDiffAt.continuousAt.preimage_mem_nhds
      (hcomp.localInverse.open_source.mem_nhds hcomp.localInverse_mem_source)
    filter_upwards [h₁, h₂] with y hy hz
    have hl := hcomp.localInverse_left_inv hy
    have hr := hcomp.localInverse.left_inv hz
    change φ (hcomp.localInverse ((Q ∘ chartAt E x) y)) = (Q ∘ chartAt E x) y at hr
    rw [hl] at hr
    exact hr.symm
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
    (hnear'.and ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)))
  let r := φ.toOpenPartialHomeomorph.restrOpen U hUopen
  have heq : EqOn (fun y ↦ (u (chartAt E x y), chartAt D (p x) (p y))) r r.source := by
    intro y hy
    have hh := (hUsub hy.2).1
    change Q (chartAt E x y) = φ y at hh
    have hc := (chartAt E x).left_inv (hUsub hy.2).2
    change (u (chartAt E x y), chartAt D (p x) (p y)) = φ y
    simpa [Q, P, hc] using hh
  let ψ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F × D) M (F × D) ∞ :=
    { toPartialEquiv :=
        { toFun := fun y ↦ (u (chartAt E x y), chartAt D (p x) (p y))
          invFun := r.invFun
          source := r.source
          target := r.target
          map_source' := by
            intro y hy
            change (u (chartAt E x y), chartAt D (p x) (p y)) ∈ r.target
            have hh : (u (chartAt E x y), chartAt D (p x) (p y)) = r y := heq hy
            rw [hh]
            exact r.map_source hy
          map_target' := by intro y hy; exact r.map_target hy
          left_inv' := by
            intro y hy
            have hh : (u (chartAt E x y), chartAt D (p x) (p y)) = r y := heq hy
            rw [hh]
            exact r.left_inv hy
          right_inv' := by
            intro y hy
            change (u (chartAt E x (r.invFun y)), chartAt D (p x) (p (r.invFun y))) = y
            have hh : (u (chartAt E x (r.invFun y)), chartAt D (p x) (p (r.invFun y))) = r (r.invFun y) := heq (r.map_target hy)
            rw [hh]
            exact r.right_inv hy }
      open_source := r.open_source
      open_target := r.open_target
      contMDiffOn_toFun := (φ.contMDiffOn_toFun.mono (by intro y hy; exact hy.1)).congr heq
      contMDiffOn_invFun := φ.contMDiffOn_invFun.mono (by intro y hy; exact hy.1) }
  exact ⟨u, ψ.isLocalDiffeomorphAt _ _ _ ⟨hxφ, hxU⟩⟩

theorem exists_submersionChart {x : M}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) (hx : p x = b) :
    ∃ C : SubmersionChart F E D p b, x ∈ C.source := by
  subst b
  obtain ⟨u, H⟩ := exists_local_coordinates e hp hd
  let φ := H.localInverse.symm
  have hxφ : x ∈ φ.source := H.localInverse_mem_target
  obtain ⟨O, hOsub, hOopen, hxO⟩ := mem_nhds_iff.mp
    (H.contMDiffAt.continuousAt.preimage_mem_nhds
      (H.localInverse.open_source.mem_nhds H.localInverse_mem_source))
  let S := (φ.source ∩ p ⁻¹' (chartAt D (p x)).source) ∩ O
  have hS : IsOpen S := (φ.open_source.inter ((chartAt D (p x)).open_source.preimage hp.continuous)).inter hOopen
  have hxS : x ∈ S := ⟨⟨hxφ, mem_chart_source D (p x)⟩, hxO⟩
  refine ⟨⟨φ, S, hS, ?_, ?_, ?_⟩, hxS⟩
  · intro y hy
    exact hy.1.1
  · intro y hy
    exact hy.1.2
  · intro y hy
    have hl := H.localInverse_left_inv hy.1.1
    have hr := H.localInverse.left_inv (hOsub hy.2)
    change φ (H.localInverse ((fun y ↦ (u (chartAt E x y), chartAt D (p x) (p y))) y)) = _ at hr
    rw [hl] at hr
    exact congrArg Prod.snd hr

end ComplexGeometry
