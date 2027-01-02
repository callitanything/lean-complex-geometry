module

public import ComplexGeometry.Surface.Inoue.Family.Quotient
import ComplexGeometry.Manifold.Quotient.QuotientModels
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The parameter fibers as embedded Inoue surfaces
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.InouePlus

variable (P : InouePlus) (u : ℂ)

theorem proj_fixed_iff (x y : InouePlane) :
    P.proj (x, u) = P.proj (y, u) ↔ (P.atParam u).proj x = (P.atParam u).proj y := by
  rw [orbitProjection_eq_iff P.FamilyGroup, orbitProjection_eq_iff (P.atParam u).extension.group]
  constructor
  · rintro ⟨g, hg⟩
    have h : P.deform u (P.reference g) ∈ (P.atParam u).extension.group := by
      rw [← P.deform_range]
      exact ⟨_, rfl⟩
    exact ⟨⟨_, h⟩, congrArg Prod.fst hg⟩
  rintro ⟨⟨g, hg⟩, hy⟩
  rw [← P.deform_range] at hg
  obtain ⟨l, rfl⟩ := hg
  refine ⟨P.reference.symm l, ?_⟩
  rw [P.smul_def, P.reference.apply_symm_apply]
  exact Prod.ext hy rfl

def inclusion : (P.atParam u).Surface → P.Total :=
  Quotient.lift (fun x ↦ P.proj (x, u)) (by
    intro x y h
    exact (P.proj_fixed_iff u x y).mpr (Quotient.sound h))

theorem inclusion_proj (x : InouePlane) :
    P.inclusion u ((P.atParam u).proj x) = P.proj (x, u) := rfl

theorem inclusion_injective : Injective (P.inclusion u) := by
  intro x y
  obtain ⟨x, rfl⟩ := (P.atParam u).quotient.surjective x
  obtain ⟨y, rfl⟩ := (P.atParam u).quotient.surjective y
  exact (P.proj_fixed_iff u x y).mp

theorem parameter_inclusion (x : (P.atParam u).Surface) :
    P.parameter (P.inclusion u x) = u := by
  obtain ⟨x, rfl⟩ := (P.atParam u).quotient.surjective x
  exact P.parameter_proj (x, u)

theorem range_inclusion : range (P.inclusion u) = P.parameter ⁻¹' {u} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact P.parameter_inclusion u x
  obtain ⟨⟨x, v⟩, rfl⟩ := P.quotient.surjective y
  intro h
  have hv : v = u := (P.parameter_proj (x, v)).symm.trans h
  exact ⟨_, (P.inclusion_proj u x).trans (by rw [hv])⟩

theorem inclusion_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (P.inclusion u) := by
  apply contMDiff_of_surjective_chart
    (isLocalDiffeomorph_orbitProjection (P.atParam u).extension.group)
    (P.atParam u).quotient.surjective
  exact P.proj_local.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := u)))

theorem closedEmbedding : Topology.IsClosedEmbedding (P.inclusion u) :=
  (P.inclusion_holomorphic u).continuous.isClosedEmbedding (P.inclusion_injective u)

theorem connected_fiber : IsConnected (P.parameter ⁻¹' {u}) := by
  rw [← P.range_inclusion]
  exact isConnected_range (P.inclusion_holomorphic u).continuous

theorem local_retraction (x : (P.atParam u).Surface) :
    ∃ r : P.Total → (P.atParam u).Surface, ContMDiffAt 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ r
      (P.inclusion u x) ∧ r ∘ P.inclusion u =ᶠ[𝓝 x] id := by
  let q := (P.atParam u).proj
  have hq : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ q :=
    isLocalDiffeomorph_orbitProjection (P.atParam u).extension.group
  obtain ⟨z, rfl⟩ := (P.atParam u).quotient.surjective x
  let r := q ∘ Prod.fst ∘ (P.proj_local (z, u)).localInverse
  refine ⟨r, ?_, ?_⟩
  · rw [P.inclusion_proj]
    exact (hq.contMDiff.comp contMDiff_fst).contMDiffAt.comp _
      (P.proj_local (z, u)).contMDiffAt_localInverse
  let U := (P.proj_local (z, u)).localInverse.target
  have hu : U ∈ 𝓝 (z, u) := (P.proj_local (z, u)).localInverse.open_target.mem_nhds
    (P.proj_local (z, u)).localInverse_mem_target
  have hv : {w : InouePlane | (w, u) ∈ U} ∈ 𝓝 z :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hu
  filter_upwards [hq.isOpenMap.image_mem_nhds hv] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  change q ((P.proj_local (z, u)).localInverse (P.proj (w, u))).1 = q w
  rw [(P.proj_local (z, u)).localInverse_left_inv hw]

end ComplexGeometry.InouePlus
