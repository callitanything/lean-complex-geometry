module

public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Torus.Basic

/-!
# Embedded elliptic curves

The parametrization is a closed embedding with holomorphic local left
inverses defined on the ambient manifold. This records regularity at every
point of the image.
-/

@[expose] public section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {Y : Type*} [TopologicalSpace Y]

def IsEmbeddedEllipticCurve (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E Y] (S : Set Y) : Prop :=
  ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
    (i : EllipticQuotient L → Y),
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ i ∧ Topology.IsClosedEmbedding i ∧ range i = S ∧
      ∀ x, ∃ r : Y → EllipticQuotient L, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ r (i x) ∧
        r ∘ i =ᶠ[𝓝 x] id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y] [T2Space Y]

theorem isEmbeddedEllipticCurve_of_line {P : ℂ × ℂ → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ P) (b : ℂ)
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (he : ∀ w v : ℂ, P (b, w) = P (b, v) ↔ w - v ∈ L) :
    IsEmbeddedEllipticCurve E (range (fun w : ℂ ↦ P (b, w))) := by
  let q := translationProjection L
  have hq := isLocalDiffeomorph_translationProjection L
  have hs : Surjective q := Quotient.mk_surjective
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let i := fun x ↦ P (b, s x)
  have hi (w : ℂ) : i (q w) = P (b, w) := (he _ _).mpr ((translationProjection_eq_iff L).mp (hs' _))
  have hd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ i := by
    apply contMDiff_of_surjective_chart hq hs
    rw [show i ∘ q = P ∘ fun w ↦ (b, w) from funext hi]
    exact hp.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hinj : Injective i := by
    intro x y h
    obtain ⟨z, rfl⟩ := hs x
    obtain ⟨w, rfl⟩ := hs y
    rw [hi, hi] at h
    exact (translationProjection_eq_iff L).mpr ((he _ _).mp h)
  have := compactSpace_complexTorus L
  refine ⟨L, inferInstance, inferInstance, i, hd, hd.continuous.isClosedEmbedding hinj, ?_, ?_⟩
  · exact Set.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; exact ⟨s x, rfl⟩,
      by rintro ⟨z, rfl⟩; exact ⟨q z, hi z⟩⟩
  intro x
  obtain ⟨z, rfl⟩ := hs x
  let r := q ∘ Prod.snd ∘ (hp (b, z)).localInverse
  refine ⟨r, ?_, ?_⟩
  · rw [hi]
    exact (hq.contMDiff.comp contDiff_snd.contMDiff).contMDiffAt.comp _
      (hp (b, z)).contMDiffAt_localInverse
  let U := (hp (b, z)).localInverse.target
  have hu : U ∈ 𝓝 (b, z) := (hp (b, z)).localInverse.open_target.mem_nhds
    (hp (b, z)).localInverse_mem_target
  have hv : {w : ℂ | (b, w) ∈ U} ∈ 𝓝 z :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hu
  filter_upwards [hq.isOpenMap.image_mem_nhds hv] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  change q ((hp (b, z)).localInverse (i (q w))).2 = q w
  rw [hi, (hp (b, z)).localInverse_left_inv hw]

end ComplexGeometry
