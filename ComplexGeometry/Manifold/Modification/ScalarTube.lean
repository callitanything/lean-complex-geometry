module

public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
import ComplexGeometry.Manifold.Extension.HartogsDescent
import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Extension.DiscreteHartogs

/-!
# Scalar descent on tubes for a finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsModificationOffFinite

open Module LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y} (hp : IsModificationOffFinite E p) {ι : Type*} (L : LineCocycle E X ι)

theorem exists_scalar_on_base (d : 2 ≤ finrank ℂ E) {U : Opens Y}
    (f : HolomorphicFunction E (fiberTube hp.holomorphic.continuous U)) :
    ∃ a : Y → ℂ, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a U ∧
      ∀ x : fiberTube hp.holomorphic.continuous U, a (p x.val) = f x := by
  obtain ⟨S,σ,hS,hσ,hr,_,hd⟩ := hp.inverse
  obtain ⟨g,he,hg⟩ := exists_local_representative f
  have hg' : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (p ⁻¹' (U : Set Y)) :=
    fun x hx ↦ (hg x hx).contMDiffWithinAt
  obtain ⟨a,ha,h⟩ := (HasCodimTwoCharts.of_isDiscrete d hS.isDiscrete).exists_descend
    hS.isClosed hp.holomorphic hσ.contMDiffOn hr hd U.isOpen hg'
  exact ⟨a,ha,fun x ↦ (h x.property).trans (he x)⟩

theorem exists_descended_pairing (d : 2 ≤ finrank ℂ E) {U : Opens Y}
    (v : (L.homLine (trivial E X)).sectionsOn (fiberTube hp.holomorphic.continuous U))
    (s : L.sections) :
    ∃ a : Y → ℂ, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a U ∧
      ∀ x : fiberTube hp.holomorphic.continuous U, a (p x.val) = v.val x * s.val x.val := by
  let W := fiberTube hp.holomorphic.continuous U
  have hv : (fun x : W ↦ v.val x * s.val x.val) ∈ (trivial E W).sections :=
    (L.restrict W).hom_mul_mem (trivial E W) v.property (L.toOpen W s).property
  exact hp.exists_scalar_on_base d ⟨_,mem_trivial_sections_iff.mp hv⟩

end ComplexGeometry.IsModificationOffFinite
