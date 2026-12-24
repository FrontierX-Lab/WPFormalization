import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ReducingResolvent

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalComplement
open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (A : H →ₗ.[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K]

/-- Away from zero the inverse on the orthogonal part extends to the whole space:
the inverse on the kernel is multiplication by `(-z)⁻¹`. -/
theorem kernel_complement_resolvent_extend
    (hK : ∀ k : K, ∃ hk : (k : H) ∈ A.domain, A ⟨k,hk⟩ = 0)
    (hV : ∀ x : A.domain, A x ∈ Kᗮ) {z : ℂ} (hz : z ≠ 0)
    (hR : IsResolventAt (part A Kᗮ) z) : IsResolventAt A z := by
  classical
  let V := Kᗮ
  obtain ⟨R, hRight, hLeft⟩ := hR
  let S := V.subtypeL.comp (R.comp V.orthogonalProjectionOnto) +
    (-z)⁻¹ • K.starProjection
  let liftK (k : K) : A.domain := ⟨k, (hK k).choose⟩
  have hLiftK (k : K) : A (liftK k) = 0 := (hK k).choose_spec
  have hdR (y : V) : R y ∈ (part A V).domain := (hRight y).choose
  let liftV (x : (part A V).domain) : A.domain :=
    ⟨(x : V), part_domain_mem_ambient A V x⟩
  have hLiftV (x : (part A V).domain) : A (liftV x) = ((part A V) x : H) :=
    (part_apply_coe A V x).symm
  let kproj := K.orthogonalProjectionOnto
  let vproj := V.orthogonalProjectionOnto
  have hsplit (x : H) : (vproj x : H) + (kproj x : H) = x := by
    change V.starProjection x + K.starProjection x = x
    exact add_comm _ _ |>.trans (K.starProjection_add_starProjection_orthogonal x)
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  refine ⟨S, ?_, ?_⟩
  · intro y
    let w := liftV ⟨R (vproj y),hdR (vproj y)⟩ + (-z)⁻¹ • liftK (kproj y)
    have hw : (w : H) = S y := rfl
    refine ⟨hw ▸ w.property, ?_⟩
    have hy := congrArg (fun v : V => (v : H)) ((hRight (vproj y)).choose_spec)
    change ((part A V) ⟨R (vproj y), hdR (vproj y)⟩ : H) -
      z • (R (vproj y) : H) = (vproj y : H) at hy
    change A w - z • (w : H) = y
    have hc := (show A w = A (liftV ⟨R (vproj y),hdR (vproj y)⟩) from by
       change A.toFun _ = A.toFun _
       dsimp only [w]
       rw [map_add, map_smul]
       change A _ + (-z)⁻¹ • A (liftK (kproj y)) = A _
       rw [hLiftK,smul_zero,add_zero])
    rw [hc, hLiftV]
    change ((part A V) ⟨R (vproj y), hdR (vproj y)⟩ : H) -
      z • ((R (vproj y) : H) + (-z)⁻¹ • (kproj y : H)) = y
    have hScalar : z * (-z)⁻¹ = -1 := by field_simp
    rw [smul_add, smul_smul, hScalar, neg_one_smul, sub_add_eq_sub_sub, hy, sub_neg_eq_add, hsplit]
  · intro x
    let xV : A.domain := x - liftK (kproj x)
    have hxV : (xV : H) = (vproj x : H) := by
      change (x : H) - (kproj (x : H) : H) = (vproj (x : H) : H)
      exact (eq_sub_of_add_eq (hsplit (x : H))).symm
    have hAxV : A xV = A x := by
      change A.toFun _ = A.toFun _
      dsimp only [xV]
      rw [map_sub]
      change A x - A (liftK (kproj x)) = A x
      rw [hLiftK, sub_zero]
    let vx := vproj (x : H)
    have hdx : (vx : H) ∈ A.domain := hxV ▸ xV.property
    have hdx' : (⟨(vx : H),hdx⟩ : A.domain) = xV := Subtype.ext hxV.symm
    have hvx : vx ∈ (part A V).domain := (part_domain_iff A V vx).mpr
      ⟨hdx, hdx'.symm ▸ hV xV⟩
    have hBV : ((part A V) ⟨vx,hvx⟩ : H) = A x := by
      rw [part_apply_coe A V]
      exact (congrArg A (Subtype.ext hxV.symm)).trans hAxV
    have hPA : vproj (A x) = ⟨A x,hV x⟩ :=
      V.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A x,hV x⟩ : V)
    have hKA : K.starProjection (A x) = 0 := by
      have hh := hsplit (A x)
      rw [hPA] at hh
      exact add_right_injective (A x) (hh.trans (add_zero _).symm)
    have hLeft' := congrArg (fun v : V => (v : H)) (hLeft ⟨vx,hvx⟩)
    have hInput : vproj (A x - z • (x : H)) = (part A V) ⟨vx,hvx⟩ - z • vx := by
      rw [map_sub,map_smul,hPA]
      exact congrArg (fun t : V => t - z • vx) (Subtype.ext hBV.symm)
    change (R (vproj (A x - z • (x : H))) : H) +
      (-z)⁻¹ • K.starProjection (A x - z • (x : H)) = (x : H)
    rw [hInput,hLeft',map_sub,map_smul,hKA,zero_sub,←neg_smul,smul_smul,inv_mul_cancel₀ hnz,one_smul]
    exact hsplit (x : H)

end WP.V5.Stage1.CriticalComplement
