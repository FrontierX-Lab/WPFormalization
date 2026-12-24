import Papers.WP.Proof.Local.IntrinsicLift.Inclusion
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPhysicalOrderedGraph

/-! The actual placement transports every primitive deck class, including boundary curves. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LiteralCutTransplant
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.IntrinsicLift WP.V5.Local.BorderedSource

universe u v
variable {B : BorderedGeometry.{u, v}} (hc : B.surface.domain = univ)
    (Q : IntrinsicPiece B) (a : PSL2) (hi : (interior Q.model.surface.domain).Nonempty)
    (hp : ∀ z ∈ Q.model.surface.domain,
      Q.point (Q.model.surface.project z) = B.surface.project (a • z))

include hc hi hp in
theorem placed_deck_mem (b : Q.model.surface.Γ) :
    pslToIsometryHom a * b.val * (pslToIsometryHom a)⁻¹ ∈ B.surface.Γ := by
  obtain ⟨p, rfl⟩ := (sourceDeckEquiv Q.model.surface).surjective b
  have hh : a * p.val * a⁻¹ ∈ sourceDeck B.surface :=
    intrinsic_deck_map_le B hc Q a hi hp ⟨p.val,p.property,rfl⟩
  change pslToIsometryHom (a * p.val * a⁻¹) ∈ B.surface.Γ at hh
  rw [map_mul,map_mul,map_inv] at hh
  exact hh

private theorem placed_deck_ext (S : QuotientSurface.{u}) (b d : S.Γ) (z : ℍ)
    (he : b.val z = d.val z) : b = d := by
  symm
  apply inv_mul_eq_one.mp
  apply S.free _ z
  change d.val.symm (b.val z) = z
  rw [he, IsometryEquiv.symm_apply_apply]

include hc hi hp in
theorem placed_curve_deck_conjugacy (γ : Q.model.curves.Primitive) :
    let g := (B.curves.representative (Q.primitiveProjection γ)).deck
    let x := (Q.model.curves.representative γ).deck
    let w := pslToIsometryHom a * x.val * (pslToIsometryHom a)⁻¹
    ∃ d : B.surface.Γ, g.val = d.val * w * d.val⁻¹ ∨ g.val = d.val * w⁻¹ * d.val⁻¹ := by
  let X := Q.model.curves.representative γ
  let Y := B.curves.representative (Q.primitiveProjection γ)
  let b : B.surface.Γ := ⟨_, placed_deck_mem hc Q a hi hp X.deck⟩
  let L (t : ℝ) := a • X.axis t
  have hb (t : ℝ) : b.val (L t) = L (t + Y.period) := by
    have he : Y.period = X.period := Q.length_preserved γ
    change a • (X.deck.val (a⁻¹ • (a • X.axis t))) = _
    rw [inv_smul_smul,X.translates,he]
  have hd (z : ℍ) : z ∈ B.surface.domain := hc.symm ▸ mem_univ z
  have hj : IsLocallyInjective B.surface.project := by
    intro z
    obtain ⟨r,hr,_,hm,_⟩ := B.surface.local_area z (by rw [hc,interior_univ];trivial)
    refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
    intro x hx y hy hxy
    exact dist_eq_zero.mp ((hm x hx y hy).symm.trans (dist_eq_zero.mpr hxy))
  obtain ⟨p,rev,h⟩ := Q.axis_map γ
  let F (t : ℝ) := Y.axis (if rev then p-t else p+t)
  have he (t : ℝ) : B.surface.project (L t) = B.surface.project (F t) :=
    (hp _ (X.in_domain t)).symm.trans (h t)
  obtain ⟨d,hd0⟩ := (B.surface.fibers _ (hd _) _ (hd _)).mp (he 0)
  have hdF : (fun t => d.val (L t)) = F := by
    refine (T2Space.isSeparatedMap B.surface.project).eq_of_comp_eq hj
      (d.val.continuous.comp ((pslToIsometryHom a).continuous.comp X.isometry.continuous))
      (Y.isometry.continuous.comp (f := fun t : ℝ => if rev then p-t else p+t) ?_) ?_ 0 hd0
    · cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    · funext t
      exact ((B.surface.fibers _ (hd _) _ (hd _)).mpr ⟨d,rfl⟩).symm.trans (he t)
  have hdt (t : ℝ) : d.val (L t) = F t := congrFun hdF t
  have hshift (t : ℝ) : (d*b*d⁻¹).val (F t) = F (t + Y.period) := by
    change d.val (b.val (d.val.symm (F t))) = _
    rw [← hdt t,IsometryEquiv.symm_apply_apply,hb,hdt]
  refine ⟨d,?_⟩
  cases rev with
  | false =>
    left
    suffices Y.deck = d*b*d⁻¹ from congrArg Subtype.val this
    apply placed_deck_ext _ _ _ (F 0)
    rw [hshift]
    simp only [F,Bool.false_eq_true,ite_false,Y.translates,add_assoc]
  | true =>
    right
    have hh : Y.deck⁻¹ = d*b*d⁻¹ := by
      apply placed_deck_ext _ _ _ (F 0)
      rw [hshift]
      change Y.deck.val.symm (Y.axis (p-0)) = Y.axis (p-(0+Y.period))
      apply Y.deck.val.injective
      rw [IsometryEquiv.apply_symm_apply,Y.translates]
      congr 1
      ring
    suffices Y.deck = d*b⁻¹*d⁻¹ from congrArg Subtype.val this
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv hh

end WP.V5.Stage1.LiteralCutTransplant
