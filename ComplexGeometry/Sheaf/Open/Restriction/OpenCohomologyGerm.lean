module

public import Oka.CartanSerre
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import Oka.ModuleSupport
import Oka.GrauertSupport

/-!
# Degree-zero cohomology of an open restriction and its germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module
open Oka Oka.Transfer Oka.Grauert Oka.Grauert.Serre Oka.Stein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U : Opens M} {x : M}

/-- Cartan–Serre on a space with the scalar action of an analytic atlas. -/
theorem atlas_finiteDimensional_of_compactSupport
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    {D : Functions Y} (a : Atlas D) {F : SheafOfModules.{0} D.R} (hF : IsCoherent F)
    (hc : IsCompact (moduleSupport F)) (q : ℕ) :
    letI := complexModule a.scalars F q
    FiniteDimensional ℂ ((under F).H q) := by
  let : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (Serre.terminal Y) a point
  have h := proper_on_support g a point_atlas (properSupport_of_compact _ hc) hF q
  have hr := finite_of_direct g.ringMap point_atlas.scalars point_atlas.scalars_onto q h.1
  rw [g.scalars a point_atlas] at hr
  exact hr

/-- A linear quotient of the global sections of a coherent module with
compact support is finite dimensional. -/
theorem finiteDimensional_of_section_quotient
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    {D : Functions Y} (a : Atlas D) {F : SheafOfModules.{0} D.R} (hF : IsCoherent F)
    (hc : IsCompact (moduleSupport F))
    {V : Type*} [AddCommGroup V] [Module ℂ V] (g : Sec F ⊤ →+ V)
    (hs : ∀ (z : ℂ) (v : Sec F ⊤), g (multSec F (a.scalars z) ⊤ v) = z • g v)
    (hg : Surjective g) : FiniteDimensional ℂ V := by
  let := complexModule a.scalars F 0
  have := atlas_finiteDimensional_of_compactSupport a hF hc 0
  let e := Sheaf.H.equiv₀ (under F) isTerminalTop
  let f : (under F).H 0 →ₗ[ℂ] V :=
    { toFun := fun u ↦ g (e u)
      map_add' := fun u v ↦ (congrArg g (map_add e u v)).trans (map_add g _ _)
      map_smul' := fun z u ↦ (congrArg g
        (Sheaf.H.equiv₀_naturality isTerminalTop (mult F (a.scalars z)) u).symm).trans
        (hs z (e u)) }
  apply Module.Finite.of_surjective f
  intro v
  obtain ⟨w,hw⟩ := hg v
  exact ⟨e.symm w,(congrArg g (e.apply_symm_apply w)).trans hw⟩

variable (a : Atlas (onOpen (holomorphicFunctions E M) U))

theorem open_scalar_eq (z : ℂ) :
    (show HolomorphicFunction E (Open.up U ⊤) from a.scalars z) =
      ⟨fun _ ↦ z,contMDiff_const⟩ := by
  apply ContMDiffMap.ext
  rintro ⟨_,y,hy,rfl⟩
  exact a.ev_scalars z ⟨y,hy⟩

end ComplexGeometry
