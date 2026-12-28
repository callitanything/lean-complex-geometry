module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Regularity of continuous lifts of local diffeomorphisms

This applies to lifts between covers, in particular to deck transformations.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

section Models

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {π : Y → Z} {p : X → Z} {f : X → Y} {x : X}

variable {F G H I J : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [TopologicalSpace H] [TopologicalSpace I] [TopologicalSpace J]
  {A : ModelWithCorners 𝕜 E H} {B : ModelWithCorners 𝕜 F I} {C : ModelWithCorners 𝕜 G J}
  [ChartedSpace H X] [ChartedSpace I Y] [ChartedSpace J Z]

theorem localDiffeomorphAt_congr_models {q k : X → Y}
    (hq : IsLocalDiffeomorphAt A B ∞ q x)
    (h : q =ᶠ[𝓝 x] k) : IsLocalDiffeomorphAt A B ∞ k x := by
  let t := hq.localInverse
  let e := t.symm
  have hqs : ∀ᶠ z in 𝓝 x, q z ∈ t.source := by
    apply hq.contMDiffAt.continuousAt.preimage_mem_nhds
    exact t.open_source.mem_nhds hq.localInverse_mem_source
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp (h.and hqs)
  let r := e.toOpenPartialHomeomorph.restrOpen U hUo
  have heq : EqOn k r r.source := by
    intro z hz
    have hz' : z ∈ e.source ∧ z ∈ U := hz
    have hqz := (hUsub hz'.2).2
    have hkz := (hUsub hz'.2).1
    have hleft := hq.localInverse_left_inv hz'.1
    have hright := t.left_inv hqz
    change k z = e z
    rw [← hkz, ← hright, hleft]
    rfl
  let d : PartialDiffeomorph A B X Y ∞ :=
    { toPartialEquiv :=
        { toFun := k
          invFun := r.invFun
          source := r.source
          target := r.target
          map_source' := by intro z hz; rw [heq hz]; exact r.map_source hz
          map_target' := by intro z hz; exact r.map_target hz
          left_inv' := by intro z hz; rw [heq hz]; exact r.left_inv hz
          right_inv' := by
            intro z hz
            change k (r.symm z) = z
            rw [heq (r.map_target hz)]
            exact r.right_inv hz }
      open_source := r.open_source
      open_target := r.open_target
      contMDiffOn_toFun := (e.contMDiffOn_toFun.mono (by
        intro z hz
        exact hz.1)).congr heq
      contMDiffOn_invFun := e.contMDiffOn_invFun.mono (by
        intro z hz
        exact hz.1) }
  have hxs : x ∈ r.source := ⟨hq.localInverse_mem_target, hxU⟩
  exact d.isLocalDiffeomorphAt _ _ _ hxs

/-- A map is locally a diffeomorphism if this holds after precomposition
with a surjective local diffeomorphism. -/
theorem isLocalDiffeomorph_of_surjective_chart
    (hf : IsLocalDiffeomorph A B ∞ f) (hs : Surjective f)
    (hc : IsLocalDiffeomorph A C ∞ (π ∘ f)) :
    IsLocalDiffeomorph B C ∞ π := by
  intro y
  obtain ⟨z, rfl⟩ := hs y
  have hl := (hf z).localInverse_isLocalDiffeomorphAt
  have he := (hf z).localInverse_left_inv (hf z).localInverse_mem_target
  have ht := hl.comp C Z (g := π ∘ f) (by rw [he]; exact hc z)
  apply localDiffeomorphAt_congr_models ht
  filter_upwards [(hf z).localInverse_open_source.mem_nhds (hf z).localInverse_mem_source]
    with w hw
  simp only [comp_apply, (hf z).localInverse_right_inv hw]

end Models

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  {π : Y → Z} {p : X → Z} {f : X → Y} {x : X}

theorem localDiffeomorphAt_congr {q k : X → Y}
    (hq : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ q x)
    (h : q =ᶠ[𝓝 x] k) : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ k x :=
  localDiffeomorphAt_congr_models hq h

theorem isLocalDiffeomorphAt_of_lift
    (hπ : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π (f x))
    (hp : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p x)
    (hf : ContinuousAt f x) (he : π ∘ f =ᶠ[𝓝 x] p) :
    IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f x := by
  have hpx : p x = π (f x) := (Filter.EventuallyEq.eq_of_nhds he).symm
  have hcomp : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞
      (hπ.localInverse ∘ p) x := hp.comp 𝓘(𝕜, E) Y (hpx ▸ hπ.localInverse_isLocalDiffeomorphAt)
  apply localDiffeomorphAt_congr hcomp
  have ht : (hπ.localInverse).target ∈ 𝓝 (f x) :=
    hπ.localInverse.open_target.mem_nhds hπ.localInverse_mem_target
  filter_upwards [he, hf.preimage_mem_nhds ht] with z hz hzt
  change hπ.localInverse (p z) = f z
  rw [← hz]
  exact hπ.localInverse_left_inv hzt

theorem isLocalDiffeomorph_of_lift
    (hπ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π)
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p)
    (hf : Continuous f) (he : π ∘ f = p) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f := by
  intro x
  exact isLocalDiffeomorphAt_of_lift (hπ (f x)) (hp x) hf.continuousAt
    (Filter.EventuallyEq.of_eq he)

/-- A map is locally a diffeomorphism if this holds after precomposition
with a surjective local diffeomorphism. -/
theorem isLocalDiffeomorph_of_comp_surjective_localDiffeomorph
    (hf : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f) (hs : Surjective f)
    (hc : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (π ∘ f)) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π :=
  isLocalDiffeomorph_of_surjective_chart hf hs hc

end ComplexGeometry
