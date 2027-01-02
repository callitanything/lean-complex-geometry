module

public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullback
public import ComplexGeometry.Divisor.LineBundle.DivisorTrivialization
public import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import Mathlib.Tactic.TypeStar

/-!
# Maps and changes of frames on pullbacks of divisor lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem IsStalkSectionAt.map {v : ∀ y, moduleStalk A y} (h : IsStalkSectionAt v x)
    (φ : A ⟶ B) : IsStalkSectionAt (fun y ↦ moduleStalkMap y φ (v y)) x := by
  obtain ⟨U,hx,a,ha⟩ := h
  refine ⟨U,hx,φ.val.app (op U) a,fun y hy ↦ ?_⟩
  rw [← moduleStalkMap_germ,ha]

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

namespace DivisorFrames

variable (F : DivisorFrames s A)
  {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace Y] [ChartedSpace D Y] {p : Y → M}
  (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)

variable (G : DivisorFrames s B) (φ : A ⟶ B)

omit [TopologicalSpace Y] in
theorem eval_change_map (i j : M) (y : Y) (v : moduleStalk A (p y)) :
    (G.generator j (p y)).eval (hz y) (moduleStalkMap (p y) φ v) =
      (G.generator j (p y)).eval (hz y) (moduleStalkMap (p y) φ (F.frame i (p y))) *
      (F.generator i (p y)).eval (hz y) v := by
  obtain ⟨u,rfl⟩ := (F.generator i (p y)).generates v
  rw [moduleStalkMap_smul,IsDivisorGenerator.eval_smul,IsDivisorGenerator.eval_smul_self,
    mul_comm]

/-- The line morphism on a manifold in the support. -/
def pullbackMap : (F.pullback hp hz).Hom (G.pullback hp hz) := by
  let a := fun y ↦ G.eval (hz y) (moduleStalkMap (p y) φ (F.frame (p y) (p y)))
  refine ⟨a,((F.pullback hp hz).mem_hom_iff_at_index (G.pullback hp hz)).mpr ?_⟩
  intro z
  let i := p z
  have hr := G.regular_eval hp hz (G.mem_domain (p z)) ((F.regular (p z)).map φ)
  apply hr.congr_of_eventuallyEq
  filter_upwards [(hp z).continuousAt.eventually ((F.domain i).isOpen.mem_nhds
    (F.mem_domain (p z)))] with y hy
  have hn := (F.pullback hp hz).factor_ne_zero ((F.pullback hp hz).mem_domain y)
    (show y ∈ (F.pullback hp hz).domain i from hy)
  apply (div_eq_iff hn).mpr
  exact (G.pullback_coeff hp hz i (fun x ↦ moduleStalkMap x φ (F.frame x x)) y).trans
    (F.eval_change_map hz G φ i i y (F.frame (p y) (p y)))

theorem pullbackMap_apply (y : Y) : (F.pullbackMap hp hz G φ).val y =
    G.eval (hz y) (moduleStalkMap (p y) φ (F.frame (p y) (p y))) := rfl

def pullbackIso (e : A ≅ B) : (F.pullback hp hz).Iso (G.pullback hp hz) where
  hom := F.pullbackMap hp hz G e.hom
  ne_zero y := ((G.generator (p y) (p y)).eval_ne_zero_iff (hz y) _).mpr
    ((F.generator (p y) (p y)).map e.hom)

theorem pullbackMap_sections (u : moduleCohomology A 0) :
    (F.pullbackMap hp hz G φ).mapSections (F.pullbackSections hp hz u) =
      G.pullbackSections hp hz (moduleCohomologyMap 0 φ u) := by
  apply Subtype.ext
  funext y
  rw [Hom.mapSections_apply,G.pullbackSections_apply,cohomologyZeroGerm_naturality]
  exact (F.eval_change_map hz G φ (p y) (p y) y _).symm

end DivisorFrames

end LineCocycle

end ComplexGeometry
