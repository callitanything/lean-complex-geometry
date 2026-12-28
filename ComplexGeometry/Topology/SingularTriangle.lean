module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Homotopy.Path

/-!
# The oriented faces of a singular triangle

We use the standard simplex and face maps of the singular simplicial
set, parametrizing its edges by the unit interval.
-/

@[expose] public noncomputable section

open Convexity unitInterval

namespace ComplexGeometry.Singular

abbrev Triangle := StdSimplex ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X]

/-- The edge opposite vertex `i` in its canonical orientation. -/
def face (i : Fin 3) (s : C(Triangle, X)) : C(I, X) :=
  s.comp ((⟨_, StdSimplex.continuous_map ℝ i.succAbove⟩ : C(StdSimplex ℝ (Fin 2), Triangle)).comp
    StdSimplex.homeomorphI.symm.toContinuousMap)

@[simp] theorem face_zero (i : Fin 3) (s : C(Triangle, X)) :
    face i s 0 = s (.single (i.succAbove 0)) := by
  simp [face]

@[simp] theorem face_one (i : Fin 3) (s : C(Triangle, X)) :
    face i s 1 = s (.single (i.succAbove 1)) := by
  simp [face]

def edgePath (u : C(I, X)) : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩

def first (s : C(Triangle, X)) : Path (s (.single 0)) (s (.single 1)) :=
  ⟨face 2 s, face_zero 2 s, face_one 2 s⟩

def second (s : C(Triangle, X)) : Path (s (.single 1)) (s (.single 2)) :=
  ⟨face 0 s, face_zero 0 s, face_one 0 s⟩

def diagonal (s : C(Triangle, X)) : Path (s (.single 0)) (s (.single 2)) :=
  ⟨face 1 s, face_zero 1 s, face_one 1 s⟩

/-- A triangle in the unit square with vertices (0,0), (0,1), (1,1). -/
theorem exists_half_square :
    ∃ s : C(Triangle, I × I), (∀ t, face 2 s t = (0, t)) ∧
      (∀ t, face 0 s t = (t, 1)) ∧ ∀ t, face 1 s t = (t, t) := by
  let s : C(Triangle, I × I) := ⟨fun w ↦
    (⟨w.weights 2, ⟨w.weights_nonneg 2, w.weights_apply_le_one 2⟩⟩,
     ⟨1 - w.weights 0, ⟨sub_nonneg.mpr (w.weights_apply_le_one 0),
       sub_le_self 1 (w.weights_nonneg 0)⟩⟩), by
    apply Continuous.prodMk
    · exact (StdSimplex.continuous_weights_apply ℝ 2).subtype_mk _
    · exact (continuous_const.sub (StdSimplex.continuous_weights_apply ℝ 0)).subtype_mk _⟩
  have hedge (t : I) : StdSimplex.homeomorphI.symm t =
      StdSimplex.duple 0 1 (unitInterval.nonneg (unitInterval.symm t))
        (unitInterval.nonneg t) (by simp) := by
    apply StdSimplex.homeomorphI.injective
    apply Subtype.ext
    simp [StdSimplex.homeomorphI_apply_coe, StdSimplex.duple]
  refine ⟨s, ?_, ?_, ?_⟩ <;> intro t <;> apply Prod.ext <;> apply Subtype.ext <;>
    simp only [face, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.coe_toContinuousMap, hedge, StdSimplex.map_duple] <;>
    simp [s, StdSimplex.duple, Fin.succAbove, unitInterval.coe_symm_eq]

/-- The relation imposed by the boundary of a singular triangle agrees
with path concatenation modulo homotopy. -/
theorem trans_homotopic_diagonal (s : C(Triangle, X)) :
    ((first s).trans (second s)).Homotopic (diagonal s) := by
  let idS : C(Triangle, Triangle) := ContinuousMap.id Triangle
  let p := (first idS).trans (second idS)
  let q := diagonal idS
  let F : I × I → Triangle := fun v ↦
    convexCombPair (R := ℝ) (unitInterval.symm v.1 : ℝ) (v.1 : ℝ) (unitInterval.nonneg _)
      (unitInterval.nonneg _) (by simp) (p v.2) (q v.2)
  have hcont : Continuous F := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, F, StdSimplex.weights_convexCombPair, add_apply,
      smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
    have hp : Continuous (fun v : I × I ↦ (p v.2).weights i) :=
      (StdSimplex.continuous_weights_apply ℝ i).comp (p.continuous.comp continuous_snd)
    have hq : Continuous (fun v : I × I ↦ (q v.2).weights i) :=
      (StdSimplex.continuous_weights_apply ℝ i).comp (q.continuous.comp continuous_snd)
    have ht : Continuous (fun v : I × I ↦ (v.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).mul hp).add (ht.mul hq)
  have hpq : p.Homotopic q := by
    refine ⟨{ toFun := F
              continuous_toFun := hcont
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      simp [F]
    · intro t
      simp [F]
    · intro t v hv
      rcases hv with hv | hv
      · subst v
        simp [F]
      · simp only [Set.mem_singleton_iff] at hv
        subst v
        simp [F]
  have hs := hpq.map s
  change (((first idS).trans (second idS)).map s.continuous).Homotopic
    ((diagonal idS).map s.continuous) at hs
  rw [Path.map_trans] at hs
  have h1 : (first idS).map s.continuous = first s := by ext t; rfl
  have h2 : (second idS).map s.continuous = second s := by ext t; rfl
  have h3 : (diagonal idS).map s.continuous = diagonal s := by ext t; rfl
  rw [h1, h2, h3] at hs
  exact hs

end ComplexGeometry.Singular
