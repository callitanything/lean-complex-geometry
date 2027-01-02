module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.Presentation
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Sections of an associated line bundle and their module structure
-/

@[expose] public section

open scoped ContDiff Manifold Topology
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite Filter
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} {e : E ≃L[ℂ] (Fin n → ℂ)} {ι : Type*}
variable {r : ℕ} {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) V)]
set_option maxHeartbeats 900000
namespace PresentationMatch
variable {L : LineCocycle E M ι} {P : HolBundle.Presentation (coordinateAtlas E M e) V r}
variable (C : PresentationMatch L P) {U : Opens M}
abbrev asModule (P : HolBundle.Presentation (coordinateAtlas E M e) V r) :
    SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf := P.sheaf

def asLine (U : Opens M) :
    (asModule P).val.obj (op U) →ₗ[(coordinateAtlas E M e).scalarSheaf.obj.obj (op U)]
      (changeBase E M e L.moduleSheaf).val.obj (op U) where
  toFun s := (⟨C.value (P.predicate.ev s), (C.isSection_iff _).mp (P.ev_section s)⟩ : L.sectionsOn U)
  map_add' s t := by
    apply Subtype.ext
    funext z
    exact congrFun ((P.read (C.index (L.indexAt z.val)) z.val).map_add (P.predicate.ev s z)
      (P.predicate.ev t z)) C.slot
  map_smul' r s := by
    apply Subtype.ext
    funext z
    exact congrFun ((P.read (C.index (L.indexAt z.val)) z.val).map_smul
      ((functionsEquiv E M e U r) z) (P.predicate.ev s z)) C.slot

def fromLine (s : L.sectionsOn U) (z : U) : V z.val :=
  P.write (C.index (L.indexAt z.val)) z.val (fun _ ↦ s.val z)

theorem value_fromLine (s : L.sectionsOn U) : C.value (C.fromLine s) = s.val := by
  funext z
  exact congrFun (P.read_write (C.source _ (L.mem_domain z.val)) (fun _ ↦ s.val z)) C.slot

theorem bijective_asLine (U : Opens M) : Function.Bijective (C.asLine U) := by
  constructor
  · intro s t h
    apply P.predicate.ext
    intro z
    apply (P.frameEquiv _ z.val (C.source _ (L.mem_domain z.val))).injective
    funext j
    rw [C.uniq j]
    exact congrArg (fun a : L.sectionsOn U ↦ a.val z) h
  · intro s
    let g : L.sectionsOn U := s
    have hs : P.IsSection U (C.fromLine g) :=
      (C.isSection_iff _).mpr (by rw [C.value_fromLine]; exact g.property)
    refine ⟨P.ofSection hs, ?_⟩
    apply Subtype.ext
    have ha : P.predicate.ev (P.ofSection hs) = C.fromLine g := funext (P.ev_ofSection hs)
    exact (congrArg (fun f ↦ C.value (U := U) f) ha).trans (C.value_fromLine g)

def matchIso : asModule P ≅ changeBase E M e L.moduleSheaf :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ (LinearEquiv.ofBijective (C.asLine W.unop) (C.bijective_asLine W.unop)).toModuleIso)
      (by intro A B j; ext; rfl))
end PresentationMatch

end ComplexGeometry.ANNSComparison
