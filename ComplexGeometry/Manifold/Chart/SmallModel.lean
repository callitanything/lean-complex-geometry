module

public import Mathlib.Geometry.Manifold.Diffeomorph
import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Shrink

/-!
# Small models of complex manifolds

A second countable $T_0$ space is small. For a complex manifold this follows
from sigma-compactness and finite dimension. Transporting the charts gives a
biholomorphic copy in `Type`. Transport of sheaves requires a separate argument.
-/

public noncomputable section

open Function Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
universe u v
variable {E : Type u} {X : Type v} {F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

@[instance_reducible] private def genericRechart (L : E ≃L[ℂ] F) : ChartedSpace F X where
  atlas := (fun e : OpenPartialHomeomorph X E ↦ e.transHomeomorph L.toHomeomorph) '' atlas E X
  chartAt x := (chartAt E x).transHomeomorph L.toHomeomorph
  mem_chart_source x := mem_chart_source E x
  chart_mem_atlas x := ⟨_, chart_mem_atlas E x, rfl⟩

private theorem genericManifold (L : E ≃L[ℂ] F) :
    letI := genericRechart (X := X) L
    IsManifold 𝓘(ℂ,F) ∞ X := by
  let := genericRechart (X := X) L
  apply isManifold_of_contDiffOn 𝓘(ℂ,F) ∞ X
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,E)) he he').1
  have hc : ContDiffOn ℂ ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
    apply h.mono
    intro z hz
    exact ⟨hz, z, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, id_comp, comp_id]
  refine L.contDiff.comp_contDiffOn (hc.comp L.symm.contDiff.contDiffOn ?_)
  intro y hy
  exact hy

private def genericEquiv (L : E ≃L[ℂ] F) :
    letI := genericRechart (X := X) L
    X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ X := by
  letI := genericRechart (X := X) L
  letI := genericManifold (X := X) L
  refine ⟨Equiv.refl X, ?_, ?_⟩
  · intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id, ?_⟩
    have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x) x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (mem_chart_source E x)
    exact L.contDiff.contMDiff.contMDiffAt.comp x he
  · intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id, ?_⟩
    have hf : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (chartAt F x) x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (mem_chart_source F x)
    apply (L.symm.contDiff.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y ↦ (L.symm_apply_apply (chartAt E x y)).symm

/-- A small complex manifold together with a biholomorphism to the original manifold. -/
structure SmallManifoldModel (E : Type u) (X : Type v) (F : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- The small underlying type. -/
  carrier : Type
  /-- The topology on the small copy. -/
  [topology : TopologicalSpace carrier]
  /-- The charts on the small copy, modeled on $F$. -/
  [charts : ChartedSpace F carrier]
  /-- The transported complex manifold structure. -/
  [manifold : IsManifold 𝓘(ℂ,F) ∞ carrier]
  /-- The biholomorphism from the copy to the original manifold. -/
  equiv : carrier ≃ₘ⟮𝓘(ℂ,F),𝓘(ℂ,E)⟯ X

/-- Construct a small manifold from a small underlying space and a linear model equivalence. -/
def smallManifoldModelOfEquiv [Small.{0} X] (h : Nonempty (E ≃L[ℂ] F)) : SmallManifoldModel E X F := by
  let L := Classical.choice h
  let Lchart : ChartedSpace F X := genericRechart L
  letI := Lchart
  letI : IsManifold 𝓘(ℂ,F) ∞ X := genericManifold L
  let h := (Shrink.homeomorph X).symm
  letI : ChartedSpace F (Shrink.{0} X) := liftAtlas F h.isLocalHomeomorph
  letI : IsManifold 𝓘(ℂ,F) ∞ (Shrink.{0} X) := isManifold_liftAtlas h.isLocalHomeomorph
  let d : Shrink.{0} X ≃ₘ⟮𝓘(ℂ,F),𝓘(ℂ,F)⟯ X :=
    (isLocalDiffeomorph_liftAtlas h.isLocalHomeomorph).diffeomorphOfBijective h.bijective
  exact { carrier := Shrink.{0} X, equiv := d.trans (genericEquiv L).symm }

attribute [instance] SmallManifoldModel.topology SmallManifoldModel.charts SmallManifoldModel.manifold

namespace SmallManifoldModel
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable (A : SmallManifoldModel E X F) (B : SmallManifoldModel E X G)

/-- The unique biholomorphism between two copies that commutes with their maps to $X$. -/
def comparison : A.carrier ≃ₘ⟮𝓘(ℂ,F),𝓘(ℂ,G)⟯ B.carrier := A.equiv.trans B.equiv.symm

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The comparison commutes with the maps to the original manifold. -/
theorem comparison_apply (x : A.carrier) : B.equiv (A.comparison B x) = A.equiv x := by
  simp [comparison]

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- A biholomorphism over the original manifold is the canonical comparison. -/
theorem comparison_unique (d : A.carrier ≃ₘ⟮𝓘(ℂ,F),𝓘(ℂ,G)⟯ B.carrier)
    (hd : ∀ x, B.equiv (d x) = A.equiv x) : d = A.comparison B := by
  ext x
  apply B.equiv.injective
  change B.equiv (d x) = B.equiv (A.comparison B x)
  rw [hd, comparison_apply]

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Compactness transfers from the original manifold to the small copy. -/
theorem compactSpace [CompactSpace X] : CompactSpace A.carrier :=
  A.equiv.toHomeomorph.symm.compactSpace

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The Hausdorff property transfers from the original manifold to the small copy. -/
theorem t2Space [T2Space X] : T2Space A.carrier :=
  A.equiv.toHomeomorph.symm.t2Space

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Connectedness transfers from the original manifold to the small copy. -/
theorem connectedSpace [ConnectedSpace X] : ConnectedSpace A.carrier :=
  A.equiv.toHomeomorph.symm.surjective.connectedSpace A.equiv.toHomeomorph.symm.continuous

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- An empty original manifold has an empty small copy. -/
theorem isEmpty [IsEmpty X] : IsEmpty A.carrier := ⟨fun x => isEmptyElim (A.equiv x)⟩

end SmallManifoldModel

/-- A second countable $T_0$ space belongs to the smallest type universe up to equivalence. -/
theorem small_of_secondCountable_t0 {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [T0Space Y] : Small.{0} Y := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis Y
  apply small_of_injective (f := fun x : Y => {n : ℕ | x ∈ b n})
  intro x y he
  apply hb.eq_iff.mpr
  rintro U ⟨n, rfl⟩
  exact Iff.of_eq (congrArg (fun S : Set ℕ => n ∈ S) he)

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- A sigma-compact manifold modeled on a finite-dimensional complex space is small. -/
theorem small_of_sigmaCompact [FiniteDimensional ℂ E] [SigmaCompactSpace X] : Small.{0} X := by
  let : SecondCountableTopology E := (modelCoordinates E).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : T1Space X := ChartedSpace.t1Space E X
  exact small_of_secondCountable_t0

/-- A small manifold can use any finite-dimensional small model of the same dimension. -/
def smallManifoldModelOfFinrank [Small.{0} X] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] (d : Module.finrank ℂ E = Module.finrank ℂ F) :
    SmallManifoldModel E X F :=
  smallManifoldModelOfEquiv ⟨ContinuousLinearEquiv.ofFinrankEq d⟩

/-- A sigma-compact manifold admits a small copy with any small model of the same dimension. -/
def smallManifoldModel [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [SigmaCompactSpace X] (d : Module.finrank ℂ E = Module.finrank ℂ F) :
    SmallManifoldModel E X F := by
  let : Small.{0} X := small_of_sigmaCompact (E := E) (X := X)
  exact smallManifoldModelOfFinrank d

/-- Use the standard finite-dimensional complex coordinate space for a small copy. -/
def standardSmallManifoldModel [FiniteDimensional ℂ E] [SigmaCompactSpace X] :
    SmallManifoldModel E X (Fin (Module.finrank ℂ E) → ℂ) := by
  let : Small.{0} X := small_of_sigmaCompact (E := E) (X := X)
  exact smallManifoldModelOfEquiv ⟨modelCoordinates E⟩

end ComplexGeometry
