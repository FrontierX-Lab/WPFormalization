import Papers.WP.Proof.Spectral.Huang.WeakNativeArea

/-! Physical readout with the true finite-area lift and the source's own catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Spectral.DetectorProof

def weakNativeTrace {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (L : ℝ) (Q c : ℕ) (p : Polynomial ℝ) : ℝ :=
  (surfaceArea g n - (c : ℝ) / truncationHeight L Q) * identityTerm b p +
    (c : ℝ) * parabolicTerm b p L Q +
    huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L)

end WP.V5.Spectral.SharpFirstMoment

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral WP.V5.Spectral.DetectorProof
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) (g n : ℕ) (X : G.Moduli g n (fun _ => 0))

variable {hD : DeckRegularity (A.model g n X).surface} {m : ℕ}
    (C : LabelledCuspGeometry (sourceGroup (A.model g n X).surface hD) m)

include hc in
theorem weak_quotient_area (hs : WP.Stable g n) :
    let _ := C.discrete
    let _ := C.free
    (OrbitSurface.area C.lift.group).real univ = surfaceArea g n := by
  dsimp only
  let := C.discrete
  let := C.free
  have h : (A.model g n X).surface.area univ = ENNReal.ofReal (surfaceArea g n) := by
    rw [(A.model g n X).gauss_bonnet]
    have he := (A.model g n X).euler_eq
    rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped g n X] at he
    have heR := congrArg (fun k : ℕ => (k : ℝ)) he
    push_cast at heR
    unfold surfaceArea
    congr 1
    congr 1
    linarith
  have hPos : 0 ≤ surfaceArea g n := by
    have hh : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by positivity) (by linarith)
  have hm := sourceIsometry_area (A.model g n X).surface (hc g n X) C.lift
  rw [← hm.map_eq, MeasureTheory.Measure.map_apply hm.measurable MeasurableSet.univ,
    preimage_univ] at h
  rw [MeasureTheory.measureReal_def, h, ENNReal.toReal_ofReal hPos]

include hc in
theorem weak_orbital_readout
    (f : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hSupp : ∀ u > T, f u = 0) :
    let _ := C.free
    (∑' p : Classes.Primitive C.lift.group × ℕ,
      Classes.length C.lift.group p.1 /
        Real.sinh ((((p.2:ℝ)+1)*Classes.length C.lift.group p.1)/2) *
          f (((p.2:ℝ)+1)*Classes.length C.lift.group p.1)) =
      huangPrimitiveOrbital H X f T := by
  let _ := C.free
  classical
  let S := (A.model g n X).surface
  let e : H.Primitive g n X ≃ Classes.Primitive C.lift.group :=
    (A.primitiveEquiv g n X).trans
      (WP.V5.Stage1.CoherentLift.primitiveEquiv S (hc g n X) (A.model g n X).curves C.lift)
  have hLen (γ : H.Primitive g n X) : Classes.length C.lift.group (e γ) = H.length γ := by
    exact (primitiveEquiv_length S (hc g n X) (A.model g n X).curves C.lift
      (A.primitiveEquiv g n X γ)).trans (A.length_eq g n X γ)
  let R (p : H.Primitive g n X × ℕ) :=
    H.length p.1 / Real.sinh ((((p.2:ℝ)+1)*H.length p.1)/2) *
      f (((p.2:ℝ)+1)*H.length p.1)
  let U := H.shortPrimitive X T
  let N (γ : H.Primitive g n X) := ⌊T/H.length γ⌋₊
  let J (γ : H.Primitive g n X) : Finset (H.Primitive g n X × ℕ) :=
    (Finset.range (N γ)).image (fun m => (γ,m))
  have hJ {γ : H.Primitive g n X} {m : ℕ} :
      (γ,m) ∈ J γ ↔ m < N γ := by simp [J]
  have hNonzero (p : H.Primitive g n X × ℕ) (hp : p ∉ U.biUnion J) : R p = 0 := by
    have hP : T < ((p.2:ℝ)+1)*H.length p.1 := by
      by_contra! h
      have hℓ := H.length_pos p.1
      have hOne : (1:ℝ) ≤ (p.2:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) p.2]
      have hL : H.length p.1 ≤ T := (le_mul_of_one_le_left hℓ.le hOne).trans h
      have hCut : p.2 + 1 ≤ N p.1 := by
        apply (Nat.le_floor_iff (div_nonneg hT hℓ.le)).mpr
        have he := (le_div_iff₀ hℓ).mpr h
        simpa only [Nat.cast_add,Nat.cast_one] using he
      exact hp (Finset.mem_biUnion.mpr ⟨p.1,(H.mem_shortPrimitive X T p.1).mpr hL,
        hJ.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self p.2) hCut)⟩)
    simp only [R,hSupp _ hP,mul_zero]
  have hDisjoint : (↑U : Set (H.Primitive g n X)).PairwiseDisjoint J := by
    intro γ _ δ _ hne
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨m,_,hm⟩ := Finset.mem_image.mp hp
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst (hm.trans hk.symm))
  have hRead (γ : H.Primitive g n X) :
      (∑ p ∈ J γ, R p) =
      ∑ k ∈ Finset.Icc 1 (N γ),
        H.length γ*f ((k:ℝ)*H.length γ)/Real.sinh ((k:ℝ)*H.length γ/2) := by
    unfold J
    rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
    refine Finset.sum_bij (fun m _ => m+1) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩
    · intro m _ k _ he
      exact Nat.succ.inj he
    · intro k hk
      have hp := Finset.mem_Icc.mp hk
      refine ⟨k-1,Finset.mem_range.mpr (by omega),?_⟩
      omega
    · intro m hm
      simp only [R,Nat.cast_add,Nat.cast_one]
      ring
  change (∑' p : Classes.Primitive C.lift.group × ℕ,
    Classes.length C.lift.group p.1 /
      Real.sinh ((((p.2:ℝ)+1)*Classes.length C.lift.group p.1)/2) *
        f (((p.2:ℝ)+1)*Classes.length C.lift.group p.1)) = _
  calc
    _ = ∑' p, R p := by
      rw [← (e.prodCongr (Equiv.refl ℕ)).tsum_eq]
      apply tsum_congr
      intro p
      have he : (e.prodCongr (Equiv.refl ℕ)) p = (e p.1,p.2) := rfl
      rw [he]
      dsimp only [R]
      rw [hLen]
    _ = ∑ p ∈ U.biUnion J, R p := tsum_eq_sum hNonzero
    _ = ∑ γ ∈ U, ∑ p ∈ J γ, R p := Finset.sum_biUnion hDisjoint
    _ = _ := Finset.sum_congr rfl (fun γ _ => hRead γ)

end WP.V5.AmbientSpectral
