import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedInterval

/-! Keep every ambient label in the prescribed slot of the opened surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery ComplexEtale ComplexEtale.Forget

variable (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

abbrev opened : Fixed :=
  ⟨g,n + 1,by unfold Stable; omega,Fin.cons 0 L,fun j => by
    cases j using Fin.cases
    · simp
    next j => simpa only [Fin.cons_succ] using hL j⟩

local notation "S₀" => opened hg L hL

theorem opened_eq (hi : L i = 0) : (S₀).L = Drop.openedLengths i L := by
  have he : Function.update L i 0 = L := by rw [← hi, Function.update_eq_self]
  rw [Drop.openedLengths,he]

def openedLabels : BoundaryList (S₀) 0 (List.ofFn L) where
  get := (indexAfter _).trans ((finCongr List.length_ofFn).trans (allAfter n))
  length_eq j := by
    rw [getElem!_pos (List.ofFn L) j.val (Finset.mem_range.mp j.property),List.getElem_ofFn]
    rfl

def index (i : Fin n) (L : Fin n → ℝ) : Other (List.ofFn L) :=
  ⟨i.val,Finset.mem_range.mpr (by simp)⟩

def markedRegion (R : ℝ) : Set (S₀).Q := {q | pairMoment 0 i.succ q < R ^ 2 / 2}

def markedMass (R : ℝ) := ((S₀).ν (markedRegion hg i L hL R)).toReal

theorem marked_eq (hi : L i = 0) {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2)
    (hb : R ≤ ShortExit.bound) : markedMass hg i L hL R = pairMass hg i L hL R := by
  have hd : 0 < WP.V5.Local.Statements.pantsDimension g (n + 1) := by
    unfold WP.V5.Local.Statements.pantsDimension
    omega
  obtain ⟨w,hw⟩ := choose_ends (S := S₀) hd 0 i.succ (Fin.succ_ne_zero _)
  let u := (Ioo 0 R).indicator (fun _ => (1 : ℝ≥0∞))
  have hu : Measurable u := measurable_const.indicator measurableSet_Ioo
  have hv := (hw.integral (openedLabels hg L hL) (index i L) u hu).2
  have hr : 2 < 2 * g + n := by omega
  have hq := Mixed.weighted hr (S₀).hp rfl hi hw hR hl hb (fun _ => 1)
  unfold u at hv
  simp_rw [hq,(S₀).section_exists.choose_spec.2 _] at hv
  have hm : MeasurableSet {q : (S₀).Q | pairMoment 0 i.succ q < R ^ 2 / 2} :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  rw [lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ,one_mul] at hv
  have ht := rest_nonneg hL i 0
  have hx := orbital_event hg _ ht hR hl hb (fun _ => 1)
  rw [lintegral_const,Measure.restrict_apply_univ,one_mul,unfold_orbital _ _ _ _ hu] at hx
  apply congrArg ENNReal.toReal
  refine hv.trans (Eq.trans ?_ hx)
  simp only [exterior,index,Description.content,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,rest,List.replicate_zero,List.append_nil,u]

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
