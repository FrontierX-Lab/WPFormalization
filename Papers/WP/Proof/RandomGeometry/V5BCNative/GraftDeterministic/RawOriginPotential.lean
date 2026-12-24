import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawHorocycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Projection

/-! The signed origin potential uses the concrete developed origin corner
decorations of the graft. The separate ideal punctures of the folds
are omitted. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas StarPrefixCarrier RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.NativeQuotient

/-- Exactly the developed origin sites, indexed by their original
nonpuncture corner and the original leaf-fold deck action. -/
abbrev GraftOriginSite (g : GraftedData) :=
  {a : GraftVertex g × Fin 3 // a.2 ≠ 2 ∨ ¬graftLeaf g a.1} × Deck (canonicalGraftGroup g)

def graftOriginSiteLog (g : GraftedData) (a : GraftOriginSite g) (z : ℍ) : ℝ :=
  Real.log (graftCornerInverseHeight g a.1.val.1 a.1.val.2
    (((canonicalGraftAtlas g).chart a.1.val.1)⁻¹ • (((a.2⁻¹ : Deck _) : PSL2) • z)))

def graftOriginPotential (g : GraftedData) (z : ℍ) : ℝ :=
  sInf (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z))

theorem graftOriginSiteLog_lipschitz (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (a : GraftOriginSite g) :
    LipschitzWith 1 (graftOriginSiteLog g a) := by
  have h := (graftCornerLog_height_lipschitz g hP hC a.1.val.1 a.1.val.2).comp
    (((isometry_smul ℍ (((canonicalGraftAtlas g).chart a.1.val.1)⁻¹)).lipschitzWith).comp
      (isometry_smul ℍ ((a.2⁻¹ : Deck _) : PSL2)).lipschitzWith)
  unfold graftOriginSiteLog
  simpa only [one_mul,Function.comp_def] using h

private theorem originSite_exists (g : GraftedData) : Nonempty (GraftOriginSite g) :=
  ⟨⟨⟨(.inl g.mark.1,0),Or.inl (by change (0 : Fin 3) ≠ 2; decide)⟩,1⟩⟩

theorem graftOriginPotential_deck (g : GraftedData) (b : Deck (canonicalGraftGroup g)) (z : ℍ) :
    graftOriginPotential g (b • z) = graftOriginPotential g z := by
  unfold graftOriginPotential
  congr 1
  ext u
  constructor
  · rintro ⟨⟨a,d⟩,rfl⟩
    refine ⟨(a,b⁻¹*d),?_⟩
    have h : b • z = (b : PSL2) • z := rfl
    rw [h]
    simp [graftOriginSiteLog,mul_smul]
  · rintro ⟨⟨a,d⟩,rfl⟩
    refine ⟨(a,b*d),?_⟩
    have h : b • z = (b : PSL2) • z := rfl
    rw [h]
    simp only [graftOriginSiteLog,Subgroup.coe_inv,Subgroup.coe_mul,
      mul_inv_rev,mul_smul]
    exact congrArg (fun q => Real.log (graftCornerInverseHeight g a.val.1 a.val.2
      (((canonicalGraftAtlas g).chart a.val.1)⁻¹ • ((d : PSL2)⁻¹ • q))))
      (inv_smul_smul (b : PSL2) z)

/-- One lower bound at an actual developed point gives lower boundedness
of the same full family at every point. -/
theorem graftOriginPotential_bddBelow (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (z₀ : ℍ)
    (h₀ : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z₀)))
    (z : ℍ) : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z)) := by
  obtain ⟨L,hL⟩ := h₀
  refine ⟨L-dist z₀ z,?_⟩
  rintro _ ⟨a,rfl⟩
  have hAt := hL (mem_range_self a)
  have hDist := (graftOriginSiteLog_lipschitz g hP hC a).dist_le_mul z₀ z
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hDist
  have hOne := (le_abs_self (graftOriginSiteLog g a z₀ - graftOriginSiteLog g a z)).trans hDist
  linarith only [hAt,hOne]

theorem graftOriginPotential_lipschitz (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (z₀ : ℍ)
    (h₀ : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z₀))) :
    LipschitzWith 1 (graftOriginPotential g) := by
  let S (z : ℍ) := range (fun a : GraftOriginSite g => graftOriginSiteLog g a z)
  have hS (z : ℍ) : (S z).Nonempty := @range_nonempty _ _ (originSite_exists g) _
  have hB := graftOriginPotential_bddBelow g hP hC z₀ h₀
  have hDiff (x y : ℍ) : graftOriginPotential g x - dist x y ≤ graftOriginPotential g y := by
    apply le_csInf (hS y)
    rintro _ ⟨a,rfl⟩
    have hx : graftOriginPotential g x ≤ graftOriginSiteLog g a x :=
      csInf_le (hB x) (mem_range_self a)
    have hd := (graftOriginSiteLog_lipschitz g hP hC a).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at hd
    have hOne := (le_abs_self (graftOriginSiteLog g a x - graftOriginSiteLog g a y)).trans hd
    linarith only [hx,hOne]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  exact ⟨by linarith only [hDiff y x,dist_comm x y],by linarith only [hDiff x y]⟩

theorem graftOriginPotential_le_corner (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (z₀ : ℍ)
    (h₀ : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z₀)))
    (v : GraftVertex g) (i : Fin 3) (hi : i ≠ 2 ∨ ¬graftLeaf g v) (z : ℍ) :
    graftOriginPotential g ((canonicalGraftAtlas g).chart v • z) ≤
      Real.log (graftCornerInverseHeight g v i z) := by
  have h := csInf_le
    (graftOriginPotential_bddBelow g hP hC z₀ h₀ ((canonicalGraftAtlas g).chart v • z))
    (mem_range_self (⟨⟨(v,i),hi⟩,1⟩ : GraftOriginSite g))
  have hEq : graftOriginSiteLog g ⟨⟨(v,i),hi⟩,1⟩ ((canonicalGraftAtlas g).chart v • z) =
      Real.log (graftCornerInverseHeight g v i z) := by
    unfold graftOriginSiteLog
    dsimp only [Prod.fst,Prod.snd]
    rw [inv_one,Subgroup.coe_one,one_smul,inv_smul_smul]
  rw [hEq] at h
  exact h

/-- The potential descends through the actual quotient with its native
metric. The bound at one point is only used to control the real infimum. -/
theorem exists_graftOrbitOriginPotential (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (z₀ : ℍ)
    (h₀ : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z₀))) :
    let := metricSpaceFromSpecification (canonicalGraftGroup g)
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification (canonicalGraftGroup g))
    ∃ f : OrbitSurface (canonicalGraftGroup g) → ℝ, LipschitzWith 1 f ∧
      ∀ z, f (projection (canonicalGraftGroup g) z) = graftOriginPotential g z := by
  let Γ := canonicalGraftGroup g
  let := metricSpaceFromSpecification Γ
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification Γ)
  let f : OrbitSurface Γ → ℝ := Quotient.lift (graftOriginPotential g) (by
    intro x y h
    obtain ⟨a,ha⟩ := h
    change a • y = x at ha
    rw [←ha,graftOriginPotential_deck])
  refine ⟨f,?_ ,fun _ => rfl⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨u,hu⟩ := projection_surjective Γ x
  obtain ⟨v,hv⟩ := projection_surjective Γ y
  rw [←hu,←hv,NNReal.coe_one,one_mul]
  obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ u v
  have hDist : dist (projection Γ u) (projection Γ v) = dist u (a • v) := by
    rw [installed_dist_eq Γ (quotientGeometrySpecification Γ),quotientDistance_projection]
    exact ha
  change dist (graftOriginPotential g u) (graftOriginPotential g v) ≤ _
  rw [hDist,←graftOriginPotential_deck g a v]
  simpa only [NNReal.coe_one,one_mul] using
    (graftOriginPotential_lipschitz g hP hC z₀ h₀).dist_le_mul u (a • v)

end WP.V5.Brownian.BC.GraftDeterministic
