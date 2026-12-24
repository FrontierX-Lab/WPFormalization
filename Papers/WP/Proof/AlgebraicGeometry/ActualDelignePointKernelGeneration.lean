import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneQuasicoherentLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricSymbol

/-! A criterion for global generation of logarithmic powers on the original
curve. The same criterion applies to all closed points, including nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.AlgebraicGeometry.AffineH1

abbrev power (e : ℕ) := actualZariskiGluedLine (opens F) (fun i j => units F i j ^ e)

variable (p : pt K ⟶ F.prestable.curve)

abbrev test (e : ℕ) := actualZariskiGluedLine_pullbackAdjoint (opens F)
  (fun i j => units F i j ^ e) p

abbrev pointed (e : ℕ) := kernel (test F p e)

abbrev canonical : (X).Modules := actualStableCanonicalModuleLine_arbitraryBase F

private theorem diag (i : Fin (A).size) : openCoefficientRestriction
    (show opens F i ≤ opens F i ⊓ opens F i from le_inf le_rfl le_rfl) (units F i i ^ e) = 1 := by
  rw [map_pow, units, actualOpenFrameTransition_diagonal (opens F) (A).frame, one_pow]

private theorem cocycle (i j k : Fin (A).size) :
    let V := opens F i ⊓ (opens F j ⊓ opens F k)
    openCoefficientRestriction (show V ≤ opens F i ⊓ opens F j from
      le_inf inf_le_left (inf_le_right.trans inf_le_left)) (units F i j ^ e) *
      openCoefficientRestriction (show V ≤ opens F j ⊓ opens F k from inf_le_right)
        (units F j k ^ e) =
    openCoefficientRestriction (show V ≤ opens F i ⊓ opens F k from
      le_inf inf_le_left (inf_le_right.trans inf_le_right)) (units F i k ^ e) := by
  simp only [units, map_pow, ← mul_pow]
  rw [actualOpenFrameTransition_cocycle (opens F) (A).frame i j k inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

variable [IsAlgClosed K] [CharZero K]

set_option maxHeartbeats 1800000 in
-- Identify the kernel in the same local frames as the original closed point test.
theorem eval_surj (hp : p ≫ q = 𝟙 _) (h : Subsingleton (pointed F p e ⟶ canonical F)) :
    Function.Surjective (actualFramedLinePower_pullbackOpen (opens F) (units F) p e ⊤) := by
  let _ := stable_reduced F
  let _ : IsProper q := F.prestable.proper
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p hp
  let _ : (X).IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  let u := fun i j => units F i j ^ e
  let L := actualZariskiGluedLine (fun i => p ⁻¹ᵁ opens F i)
    (actualZariskiGluedLine_restrictTransition (opens F) u p)
  let _ : (power F e).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (opens F) (A).frame (A).covers e
  let _ : L.IsLocallyFree := actualZariskiGluedLine_locallyFree _ _
    (actualZariskiGluedLine_pullbackTransition_diag (opens F) u (diag F) p)
    (actualZariskiGluedLine_pullbackTransition_cocycle (opens F) u (cocycle F) p)
    (p.iSup_preimage_eq_top (A).covers)
  let N := (Scheme.Modules.pushforward p).obj L
  let _ : N.IsQuasicoherent := affine_push_qc p L
  let B (x : X) := actualRelativeCanonicalModuleFrameChoice_arbitraryBase q
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x
  let δ : power F e ⟶ N := test F p e
  apply dual_surjective δ q (stable_fibre F) B
  · intro W hW
    exact actualFramedLinePower_pullbackOpen_surjective_of_closedImmersion
      (opens F) (units F) p (A).covers e hW
      (actualOpenFrameTransition_diagonal (opens F) (A).frame)
      (fun i j k => actualOpenFrameTransition_cocycle (opens F) (A).frame i j k inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
  · exact ⟨fun a b => (globalHomEquiv (X) (pointed F p e) (canonical F)).injective (h.elim _ _)⟩

theorem generated (h : ∀ t : pt K ⟶ X, t ≫ q = 𝟙 _ →
    Subsingleton (pointed F t e ⟶ canonical F)) : Generated F e := by
  let _ : IsProper q := F.prestable.proper
  let _ : JacobsonSpace ↥(X) := LocallyOfFiniteType.jacobsonSpace q
  let V := ⨆ s : Sections F e, nv s
  intro x
  have hx : x ∈ V := by
    by_contra hx
    obtain ⟨z,hz,hzC⟩ := nonempty_inter_closedPoints (Z := (V : Set X)ᶜ) ⟨x,hx⟩
      V.isOpen.isClosed_compl.isLocallyClosed
    let t := pointOfClosedPoint q z hzC
    have ht : t ≫ q = 𝟙 _ := pointOfClosedPoint_comp q z hzC
    have hv (w : pt K) : t w = z := pointOfClosedPoint_apply q z hzC w
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top z)
    have hti : ⊤ ≤ t ⁻¹ᵁ W (opens F) i := fun w _ =>
      show t w ∈ W (opens F) i from hv w ▸ (show z ∈ W (opens F) i from ⟨trivial,hi⟩)
    obtain ⟨s,hs⟩ := actualFramedLinePower_rationalFrameEvaluation_surjective
      (opens F) (units F) t hti e (diag F) (cocycle F) (eval_surj F t ht (h t ht)) 1
    have hm : t (IsLocalRing.closedPoint K) ∈ nv s :=
      (actualLinePowerRationalFrameEvaluation_ne_zero_iff (opens F) (units F) t hti
        (unit F) s).mp (hs ▸ one_ne_zero)
    rw [hv] at hm
    exact hz (Opens.mem_iSup.mpr ⟨s,hm⟩)
  exact Opens.mem_iSup.mp hx

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
