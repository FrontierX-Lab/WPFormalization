import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusZero

/-! Every joint exterior indicator is the Liouville density after the sharp angular cuts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


variable {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}
    {D : ReferencePants (actualWPReference g n h) (actualWPPeripheral g n h) g}
    {k : Fin (WP.dimension g n)}

variable {κ : Type} [Fintype κ] {p q : κ → Fin n}
    (A : ∀ i, TurnAtlas h (p i) (q i)) {Ω : Alt (WP.dimension g n) 2}

variable {Q : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2}

def cut {p q : Fin n} (B : TurnAtlas h p q) (a : ℝ) (s : V → U₀) (x : V) : Alt d₀ 2 :=
  if pairMoment p q (s x) < a then shift h B a s x else 0

omit [Fintype κ] in
theorem selected (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    {a : κ → ℝ} (ha : Tiny a) (hc : ContinuousAt Q x)
    (ht : Bands h p q A a s x) (hm : ∃ᶠ y in 𝓝 x, Listens h s Q y) (T : Finset κ) :
    liouville (Q x + ∑ i ∈ T, cut h (A i) (a i) s x) =
      (∏ i ∈ T, if pairMoment (p i) (q i) (s x) < a i then (0 : ℝ) else 1) *
        liouville (Q x) := by
  classical
  let J := T.filter (fun i => pairMoment (p i) (q i) (s x) < a i)
  by_cases hv : J.Nonempty
  · obtain ⟨i,hi⟩ := hv
    have he (t : J) : pairMoment (p t) (q t) (s x) < a t := (Finset.mem_filter.mp t.property).2
    have hz : (∏ i ∈ T, if pairMoment (p i) (q i) (s x) < a i then (0 : ℝ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mp hi).1 (ite_eq_left (Finset.mem_filter.mp hi).2)
    rw [hz,zero_mul]
    have hv' : Nonempty J := ⟨⟨i,hi⟩⟩
    have hzero := vanishes h (κ := J) (p := fun t => p t) (q := fun t => q t)
      (fun t => A t) hs (fun t => hp t)
      (fun u v hne => hd _ _ (fun e => hne (Subtype.ext e))) (fun t => hA t)
      (a := fun t => a t) (fun t => ha t) hc (fun t => ht t) hm he
    unfold cut
    rw [← Finset.sum_filter]
    exact (congrArg (fun Z => liouville (Q x + Z))
      (Finset.sum_finset_coe (fun i => shift h (A i) (a i) s x) J).symm).trans hzero
  have hr i (hi : i ∈ T) : ¬ pairMoment (p i) (q i) (s x) < a i :=
    fun he => hv ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  rw [Finset.sum_eq_zero (fun i hi => by rw [cut,ite_eq_right (hr i hi)]),
    Finset.prod_eq_one (fun i hi => ite_eq_right (hr i hi)),add_zero,one_mul]

def pieces (a : κ → ℝ) (s : V → U₀) (Q : V → Alt d₀ 2) (x : V) :=
  ∑ T ∈ (Finset.univ : Finset κ).powerset, (-1 : ℝ) ^ T.card *
    liouville (Q x + ∑ i ∈ T, cut h (A i) (a i) s x)

theorem interior (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    {a : κ → ℝ} (ha : Tiny a) (hc : ContinuousAt Q x)
    (ht : Bands h p q A a s x) (hm : ∃ᶠ y in 𝓝 x, Listens h s Q y) :
    pieces h A a s Q x =
      {y | ∀ i, pairMoment (p i) (q i) (s y) < a i}.indicator
        (fun y => liouville (Q y)) x := by
  classical
  let f (i : κ) := if pairMoment (p i) (q i) (s x) < a i then (0 : ℝ) else 1
  have he : pieces h A a s Q x = (∏ i, (1 - f i)) * liouville (Q x) := by
    rw [pieces,Finset.prod_sub (fun _ => 1) f,Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [selected h A hs hp hd hA ha hc ht hm,Finset.prod_const_one,mul_one,mul_assoc]
  rw [he]
  by_cases hu : ∀ i, pairMoment (p i) (q i) (s x) < a i
  · rw [indicator_of_mem (show x ∈ {y | ∀ i, pairMoment (p i) (q i) (s y) < a i} from hu),
      Finset.prod_eq_one (fun i _ => by simp [f,hu i]),one_mul]
  rw [indicator_of_notMem
    (show x ∉ {y | ∀ i, pairMoment (p i) (q i) (s y) < a i} from hu)]
  obtain ⟨i,hi⟩ := not_forall.mp hu
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi]),zero_mul]

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
