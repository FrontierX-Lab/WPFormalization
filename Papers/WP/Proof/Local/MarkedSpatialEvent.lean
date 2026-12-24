import Papers.WP.Proof.Local.MarkedSpatialCovariance

/-! Uniform covariance approximation on the original leaf event.
A common prefix is charged only once, including when one path stops. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

def shared : List ℕ → List ℕ → ℕ
  | i :: p, j :: q => if i = j then shared p q + 1 else 0
  | _, _ => 0

abbrev sigmaSq : ℝ := actualBlackKestenLabelSecondMoment.toReal

def Controlled (s : MarkedSpatialShape) (D : ℕ) (a b : ℝ) : Prop :=
  ∀ p : List Slot, Reaches s p → p.length ≤ D →
    |b + (p.map (slotMoment 1)).sum - p.length * sigmaSq| ≤ a

theorem controlled_of_code {s : MarkedSpatialShape} {D : ℕ} {a : ℝ}
    (hs : s.code ∉ badPrefix 1 D a) : s.Controlled D a 0 := by
  intro p hp hd
  have hh := pathMoment_bound hs (address p) ((reaches_iff_address _ _).mpr ⟨p,hp,rfl⟩)
    (by simpa [address] using hd)
  rw [hp.pathMoment_eq,show (address p).length = p.length by simp [address],
    show (1 : ℕ) + 1 = 2 from rfl,oneStep_variance] at hh
  rw [zero_add]
  exact hh.le

theorem Controlled.offset {s : MarkedSpatialShape} {D : ℕ} {a b : ℝ}
    (h : s.Controlled D a b) : |b| ≤ a := by
  simpa using h [] (.here s) (Nat.zero_le D)

theorem Controlled.child {m : ℕ × ℕ} {q : Fin m.1 → MarkedSpatialShape}
    {D : ℕ} {a b : ℝ} (h : (node m q).Controlled (D + 1) a b) (i : Fin m.1) :
    (q i).Controlled D a (b + slotMoment 1 ⟨m,i⟩ - sigmaSq) := by
  intro p hp hd
  have hh := h _ (.next i hp) (by simpa using hd)
  rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hh
  convert hh using 2
  ring

theorem Controlled.step {m : ℕ × ℕ} {q : Fin m.1 → MarkedSpatialShape}
    {D : ℕ} {a b : ℝ} (h : (node m q).Controlled (D + 1) a b) (i : Fin m.1) :
    slotMoment 1 ⟨m,i⟩ ≤ sigmaSq + 2 * a := by
  linarith [(abs_le.mp h.offset).1,(abs_le.mp (h.child i).offset).2]

theorem Controlled.covariance {s : MarkedSpatialShape} {D : ℕ} {a b : ℝ}
    (h : s.Controlled D a b) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    {p v : List Slot} (hp : Reaches s p) (hv : Reaches s v)
    (hd : p.length ≤ D) (he : v.length ≤ D) :
    |b + s.pathCov (address p) (address v) -
      shared (address p) (address v) * sigmaSq| ≤ 2 * sigmaSq + 5*a := by
  have hσ : 0 ≤ sigmaSq := ENNReal.toReal_nonneg
  have ha := (abs_nonneg b).trans h.offset
  induction s generalizing D b p v with
  | node m q ih =>
    have ho := h.offset
    have hbase : |b| ≤ 2 * sigmaSq + 5*a := by linarith
    cases hp with
    | here =>
      change |b + (node m q).pathCov [] _ - shared [] _ * sigmaSq| ≤ _
      simpa [pathCov_nil_left,shared] using hbase
    | @next _ _ i p hp =>
      cases hv with
      | here =>
        change |b + (node m q).pathCov (i.val :: address p) [] -
          shared (i.val :: address p) [] * sigmaSq| ≤ _
        simpa [pathCov_nil_right,shared] using hbase
      | @next _ _ j v hv =>
        cases D with
        | zero => simp at hd
        | succ D =>
          rw [mass] at hs
          have hm := (mul_ne_zero_iff.mp hs).1
          change |b + (node m q).pathCov (i.val :: address p) (j.val :: address v) -
            shared (i.val :: address p) (j.val :: address v) * sigmaSq| ≤ _
          by_cases hij : i = j
          · subst j
            have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2) i
              (Finset.mem_univ i)
            have hh := ih i (h.child i) hi hp hv (by simpa using hd) (by simpa using he)
            rw [pathCov_same,shared,ite_eq_left rfl,Nat.cast_add,Nat.cast_one]
            convert hh using 2
            ring
          · rw [shared,ite_eq_right (show i.val ≠ j.val from fun e => hij (Fin.ext e)),
              Nat.cast_zero,zero_mul,sub_zero]
            refine (abs_add_le _ _).trans ?_
            have hh := pathCov_split m q i j (address p) (address v) hij hm
            linarith [h.step i,h.step j]

def covFailure (D : ℕ) (a : ℝ) : Set (List (ℕ × ℕ)) :=
  {w | ∃ s : MarkedSpatialShape, s.code = w ∧
    originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧
    ∃ u ∈ s.cylinder.rankPaths, ∃ v ∈ s.cylinder.rankPaths,
      u.length ≤ D ∧ v.length ≤ D ∧
      2 * sigmaSq + 5 * a < |s.pathCov u v - shared u v * sigmaSq|}

theorem covFailure_le (D : ℕ) (a : ℝ) : covFailure D a ⊆ badPrefix 1 D a := by
  rintro w ⟨s,rfl,hs,u,hu,v,hv,hd,he,hh⟩
  obtain ⟨p,hp,rfl⟩ := (reaches_iff_address s u).mp hu
  obtain ⟨q,hq,rfl⟩ := (reaches_iff_address s v).mp hv
  by_contra h
  have hC := (controlled_of_code h).covariance hs hp hq (by simpa [address] using hd)
    (by simpa [address] using he)
  rw [zero_add] at hC
  exact hh.not_ge hC

theorem fixed_covariance_vanishes (K : ℝ) (hK : 0 ≤ K)
    (D : ℕ → ℕ) (hD : ∀ᶠ N in atTop, (D N : ℝ) ≤ K * Real.sqrt N) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real
      (ordinaryMarkedWordReadout ⁻¹' covFailure (D N)
        ((1 + K * momentConst 1) * (N : ℝ) ^ ((9:ℝ)/32)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (fixed_prefix_vanishes 1 K hK D hD) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  let := ChildLaw.conditionedChild_probability N hn
  exact measureReal_mono (preimage_mono (covFailure_le _ _))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
