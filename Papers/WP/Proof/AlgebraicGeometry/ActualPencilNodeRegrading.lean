import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodePencil
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPencilFrame

/-! The high pencil keeps its node parameters under regrading of the actual transition functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

private def data : Prop :=
  ∃ s t : Γ(actualZariskiGluedLine O u, ⊤),
    ((⨆ i, X.basicOpen (s.val i)) ⊔ (⨆ i, X.basicOpen (t.val i))) = ⊤ ∧
    ∀ (j : Nodes p) (i : ι) (hi : j.val ∈ O i), ∃ w : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) =
        Ideal.span {X.presheaf.germ (⊤ ⊓ O i) j.val ⟨trivial,hi⟩ (s.val i), w}

private def affine : Prop :=
  ∀ s : Γ(actualZariskiGluedLine O u, ⊤), IsAffineOpen (⨆ i, X.basicOpen (s.val i))

local notation "v" => powerTransition O u
local notation "L'" => fun d => actualZariskiLinePowerSections O (v d) 1
local notation "D'" => fun d => @actualZariskiLinePowerSections_nonvanishing X ι O (v d) 1

theorem high_affine [IsProper p] [Finite ι] [X.IsSeparated]
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : L d), IsAffineOpen (D s) ∧ x ∈ D s)
    (d : ℕ) (hd : 0 < d) :
    ∀ s : (L') d, IsAffineOpen ((D') d s) := by
  have hA (i) : IsAffineOpen ((⊤ : X.Opens) ⊓ O i) := by rw [top_inf_eq]; exact hO i
  have hJ (i j) : IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (hO i).inf (hO j)
  change affine O (fun i j => v d i j ^ 1)
  rw [show (fun i j => v d i j ^ 1) = (fun i j => u i j ^ d) from
    funext fun _ => funext fun _ => pow_one _]
  exact fun s => actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
    O u hA hJ hu p cover (d := d) s hd

set_option maxHeartbeats 1300000 in
-- Both gradings are written as actual powers of the initial transition functions.
theorem high_params [IsProper p] [IsAlgClosed K] [Infinite K] [NoetherianSpace X]
    [IsLocallyNoetherian X] [X.IsSeparated] [Finite ι] (hn : AtWorstNodal p)
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : L d), IsAffineOpen (D s) ∧ x ∈ D s) :
    ∃ (d : ℕ) (_ : 2 ≤ d) (s t : (L') d),
      (D') d s ⊔ (D') d t = ⊤ ∧ Params p O (v d) s := by
  have hA (i) : IsAffineOpen ((⊤ : X.Opens) ⊓ O i) := by rw [top_inf_eq]; exact hO i
  have hJ (i j) : IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (hO i).inf (hO j)
  obtain ⟨d,hd,a,b,_,_,hab⟩ := exists_geometric_pencil p O u hn hA hJ hu cover
  have hv (i j) : IsUnit (v d i j) := (hu i j).pow d
  obtain ⟨s,t,hc,hN⟩ := denominator p O (v d) hn hv (fun x => by
    have h : x ∈ (D') d a ⊔ (D') d b := hab.symm ▸ Opens.mem_top _
    exact h.elim (fun h => ⟨a,h⟩) (fun h => ⟨b,h⟩))
  obtain ⟨r,hr,z,w,hzw,hz⟩ := parametrized_pencil p O (v d) hn hO hv s t
    (high_affine p O u hO hu cover d (by omega) t) hc hN
  refine ⟨d*r, hd.trans (Nat.le_mul_of_pos_right _ hr), ?_⟩
  change data p O (fun i j => v (d*r) i j ^ 1)
  rw [show (fun i j => v (d*r) i j ^ 1) = (fun i j => v d i j ^ r) from
    funext fun _ => funext fun _ => (pow_one _).trans (pow_mul _ _ _)]
  exact ⟨z,w,hzw,hz⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
