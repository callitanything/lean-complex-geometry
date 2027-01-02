module

public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule

/-!
# Frames for a line on an effective divisor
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

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

variable {e e' : moduleStalk A x}

theorem IsDivisorGenerator.eval_change (h : IsDivisorGenerator s e)
    (k : IsDivisorGenerator s e') (hx : s.val x = 0) (v : moduleStalk A x) :
    h.eval hx v = h.eval hx e' * k.eval hx v := by
  obtain ⟨u,rfl⟩ := k.generates v
  rw [h.eval_smul,k.eval_smul_self,mul_comm]

theorem IsDivisorGenerator.eval_ne_zero_iff (h : IsDivisorGenerator s e)
    (hx : s.val x = 0) (v : moduleStalk A x) :
    h.eval hx v ≠ 0 ↔ IsDivisorGenerator s v := by
  constructor
  · intro hn
    obtain ⟨u,rfl⟩ := h.generates v
    rw [h.eval_smul_self] at hn
    exact h.smul_of_unit ((holomorphicGerms.isUnit_iff u).mpr hn)
  · intro k he
    have hh := h.eval_change k hx e
    rw [h.eval_self,he,zero_mul] at hh
    exact one_ne_zero hh

/-- One family of generators for each center. Such a family is required
to come from a section near its center, and may be arbitrary elsewhere. -/
structure DivisorFrames (s : L.sections) (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) where
  frame : M → ∀ y, moduleStalk A y
  generator : ∀ i y, IsDivisorGenerator s (frame i y)
  regular : ∀ i, IsStalkSectionAt (frame i) i

namespace DivisorFrames

variable (F : DivisorFrames s A)

def domain (i : M) : Opens M :=
  ⟨{y | IsStalkSectionAt (F.frame i) y},isOpen_iff_mem_nhds.mpr fun _ h ↦
    IsStalkSectionAt.eventually h⟩

theorem mem_domain (y : M) : y ∈ F.domain y := F.regular y

include F in
theorem isDivisorLine : IsDivisorLine s A :=
  fun y ↦ ⟨F.frame y,F.regular y,Eventually.of_forall (F.generator y)⟩

def eval (hx : s.val x = 0) : moduleStalk A x →ₗ[ℂ] ℂ := (F.generator x x).eval hx

end DivisorFrames

theorem IsDivisorLine.nonempty_frames (h : IsDivisorLine s A) : Nonempty (DivisorFrames s A) := by
  classical
  choose e he he' using h
  let v (i y : M) := if IsDivisorGenerator s (e i y) then e i y else e y y
  refine ⟨⟨v,?_,?_⟩⟩
  · intro i y
    unfold v
    split
    · assumption
    · exact (he' y).self_of_nhds
  intro i
  obtain ⟨U,hi,a,ha⟩ := he i
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp (he' i)
  let W : Opens M := U ⊓ ⟨D,ho⟩
  have hj : W ≤ U := inf_le_left
  refine ⟨W,⟨hi,hd⟩,rst A hj a,fun y hy ↦ ?_⟩
  rw [moduleGerm_res,ha]
  exact (ite_eq_left (hD hy.2)).symm

/-- A choice of frames for forming pullbacks to manifolds in the support. -/
def IsDivisorLine.frames (h : IsDivisorLine s A) : DivisorFrames s A :=
  h.nonempty_frames.some

end LineCocycle

end ComplexGeometry
