module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
public import Oka.PointCohomology
public import Oka.FiniteCohomology
public import Oka.Shift

/-!
# Surjectivity in degree one from vanishing in degree two
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

/-- The pushed injective term remains flasque as an abelian sheaf. -/
theorem term_acyclic_on_base (q n : ℕ) :
    Subsingleton ((under (push σ (term J q))).H (n + 1)) := by
  let : Injective (term J q) := J.injective q
  exact flasque_acyclic n (push_flasque f (Oka.Grauert.flasque (term J q)))

/-- If the second cohomology of the degree-zero pushforward vanishes, the
boundary sheaf has vanishing first cohomology. -/
theorem boundaries_acyclic_one (h₂ : Subsingleton ((under (push σ M)).H 2)) :
    Subsingleton ((under (boundaries σ J)).H 1) := by
  have hz := term_acyclic_on_base σ J 0 0
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := Sheaf.H.longSequence_exact₃
    (under_exact (firstRow_shortExact σ J)) x rfl (h₂.elim _ _)
  obtain ⟨v, rfl⟩ := Sheaf.H.longSequence_exact₃
    (under_exact (firstRow_shortExact σ J)) y rfl (h₂.elim _ _)
  rw [hz.elim u v]

theorem pointClass_surjective (h₂ : Subsingleton ((under (push σ M)).H 2)) :
    Function.Surjective (pointClass σ J 1) := by
  have hz := boundaries_acyclic_one σ J h₂
  have he := lift_of_vanish (under_exact (secondRow_shortExact σ J)) hz
  exact he.comp (topSec σ (syz J 1)).symm.surjective

end DirectImage

end ComplexGeometry
