import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjDenominators
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! An ideal sheaf is zero if it contains no high homogeneous section in the original frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (I : X.IdealSheafData)

private abbrev res {V U : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem clearIdeal (A : X.affineOpens) (s a : Γ(X, A))
    (h : res (X.basicOpen_le s) a ∈ I.ideal (X.affineBasicOpen s)) :
    ∃ n : ℕ, s ^ n * a ∈ I.ideal A := by
  let := A.2.isLocalization_basicOpen s
  rw [← I.map_ideal_basicOpen A s] at h
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers s) Γ(X, X.basicOpen s)
      (I.ideal A) a).mp h
  exact ⟨n, hn⟩

variable (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Power" => actualZariskiLinePowerSections O u
local notation "Grade" => actualZariskiLineSectionRing_grade O u

private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev W {d : ℕ} (s : Power d) := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev D {d : ℕ} (s : Power d) (i : ι) := actualZariskiLinePowerSections_chartOpen O u s i

private theorem productCoefficients {d k : ℕ} (s : Power d) (a : Power k) (N : ℕ) :
    ∃ b : Power (N • d + k), ∀ i, b.val i = s.val i ^ N * a.val i := by
  let z := actualZariskiLineSectionRing_gradeInclusion O u d s
  let x := actualZariskiLineSectionRing_gradeInclusion O u k a
  have hz : z ∈ Grade d := ⟨s, rfl⟩
  have hx : x ∈ Grade k := ⟨a, rfl⟩
  have mem : z ^ N * x ∈ Grade (N • d + k) :=
    SetLike.mul_mem_graded (SetLike.pow_mem_graded N hz) hx
  obtain ⟨b, hb⟩ := mem
  refine ⟨b, fun i => ?_⟩
  have h := congrArg (actualZariskiLineSectionRing_chart O u i) hb
  change actualZariskiLineSectionRing_chart O u i (DirectSum.of Power (N • d + k) b) =
    actualZariskiLineSectionRing_chart O u i (z ^ N * x) at h
  rw [actualZariskiLineSectionRing_chart_of, map_mul, map_pow] at h
  change b.val i = actualZariskiLineSectionRing_chart O u i (DirectSum.of Power d s) ^ N *
    actualZariskiLineSectionRing_chart O u i (DirectSum.of Power k a) at h
  rwa [actualZariskiLineSectionRing_chart_of, actualZariskiLineSectionRing_chart_of] at h

variable [Finite ι] (hO : ∀ i, IsAffineOpen (C O i)) (hJ : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j))

private abbrev Detect (m : ℕ) : Prop :=
  ∀ l, m ≤ l → ∀ b : Power l, (∀ i, b.val i ∈ I.ideal ⟨C O i, hO i⟩) → b = 0

include hJ hu in
private theorem onPositiveOpen (m : ℕ) (detect : Detect I O u hO m)
    {d : ℕ} (hd : 0 < d) (s : Power d)
    (hW : IsAffineOpen (W O u s)) (r : Γ(X, W O u s)) (hr : r ∈ I.ideal ⟨W O u s, hW⟩) :
    r = 0 := by
  obtain ⟨k, a, ha⟩ := actualZariskiLineSectionProj_exists_global_numerator O u s hO hJ hu r
  have hD (i : ι) : D O u s i ≤ W O u s := le_iSup (D O u s) i
  have hC (i : ι) : D O u s i ≤ C O i := X.basicOpen_le (s.val i)
  have hn (i : ι) : ∃ n : ℕ, s.val i ^ n * a.val i ∈ I.ideal ⟨C O i, hO i⟩ := by
    let B : X.affineOpens := ⟨C O i, hO i⟩
    let L := X.affineBasicOpen (U := B) (s.val i)
    refine clearIdeal I B (s.val i) (a.val i) ?_
    have hh : res (hD i) r ∈ I.ideal L :=
      I.ideal_le_comap_ideal (U := L) (V := ⟨W O u s, hW⟩) (hD i) hr
    have he : res (hC i) (a.val i) = res (hC i) (s.val i) ^ k * res (hD i) r := ha i
    change res (hC i) (a.val i) ∈ I.ideal L
    rw [he]
    exact Ideal.mul_mem_left _ _ hh
  choose n hn' using hn
  let := Fintype.ofFinite ι
  let N := m + Finset.univ.sup n
  have hm : m ≤ N • d + k • d := by
    rw [Nat.nsmul_eq_mul]
    have hle : m ≤ N := Nat.le_add_right _ _
    exact hle.trans ((Nat.le_mul_of_pos_right N hd).trans (Nat.le_add_right _ _))
  obtain ⟨b, hb⟩ := productCoefficients O u s a N
  have hbI (i : ι) : b.val i ∈ I.ideal ⟨C O i, hO i⟩ := by
    have hi : n i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    rw [hb, ← Nat.sub_add_cancel hi, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hn' i)
  have hb0 := detect _ hm b hbI
  refine X.sheaf.eq_of_locally_eq' (D O u s) (W O u s)
    (fun i => homOfLE (hD i)) le_rfl r 0 (fun i => ?_)
  have eq : s.val i ^ N * a.val i = 0 := by
    rw [← hb i, hb0]
    rfl
  have hz := congrArg (res (hC i)) eq
  have hv : IsUnit (res (hC i) (s.val i)) := X.toRingedSpace.isUnit_res_basicOpen (s.val i)
  change res (hC i) (s.val i ^ N * a.val i) = res (hC i) 0 at hz
  have he : res (hC i) (a.val i) = res (hC i) (s.val i) ^ k * res (hD i) r := ha i
  rw [map_mul, map_pow, he, map_zero, (hv.pow N).mul_right_eq_zero,
    (hv.pow k).mul_right_eq_zero] at hz
  exact hz.trans (map_zero (res (hD i))).symm

include hJ hu in
/-- Every local element of an ideal on an affine positive chart has a global numerator.
Another uniform power makes it an ideal section in every frame and raises its degree
past the specified bound. Hence these sections detect the entire ideal sheaf. -/
theorem actualPositivePowerIdeal_eq_bot (m : ℕ) (detect : Detect I O u hO m)
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Power d),
      IsAffineOpen (W O u s) ∧ x ∈ W O u s) : I = ⊥ := by
  choose d hd s hW using cover
  let A (x : X) : X.affineOpens := ⟨W O u (s x), (hW x).1⟩
  have h : ⨆ x, (A x).val = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (hW x).2⟩
  apply le_bot_iff.mp
  refine Scheme.IdealSheafData.le_of_iSup_eq_top A h ?_
  intro x r hr
  exact (Ideal.mem_bot).mpr (onPositiveOpen I O u hO hJ hu m detect
    (hd x) (s x) (hW x).1 r hr)

end WP.AlgebraicGeometry
