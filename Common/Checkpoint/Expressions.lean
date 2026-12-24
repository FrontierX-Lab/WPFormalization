import Lean

/-! The expression-DAG decoder used to restore the seven missing v5
kernel checkpoints. Its wire format matches the project audit codec
in `audit/stage2/cusp20-evidence/RawCodec.lean`. -/

namespace WP.CheckpointRecovery.ExpressionCodec

open Lean

inductive Value where
  | string : String → Value
  | name : Name → Value
  | level : Level → Value
  | substring : Substring.Raw → Value
  | info : SourceInfo → Value
  | stx : Syntax → Value
  | data : DataValue → Value
  | metadata : MData → Value
  | expr : Expr → Value
private def bad {α} (s : String) : Except String α := .error s
private def arr (j : Json) := j.getArr?
private def str (j : Json) := j.getStr?
private def nat (j : Json) : Except String Nat := do
  let s ← str j
  let some n := s.toNat? | bad "invalid decimal Nat"
  if toString n != s then bad "noncanonical decimal Nat" else pure n
private def integer (j : Json) : Except String Int := do
  let s ← str j
  let some n := s.toInt? | bad "invalid decimal Int"
  if toString n != s then bad "noncanonical decimal Int" else pure n
private def val (vs : Array Value) (j : Json) : Except String Value := do
  let id ← j.getNat?
  match vs[id]? with | some v => pure v | none => bad "forward/self/out-of-range reference"
private def stringV (vs : Array Value) (j : Json) : Except String String := do
  let .string v ← val vs j | bad "reference is not String"
  pure v
def nameV (vs : Array Value) (j : Json) : Except String Name := do
  let .name v ← val vs j | bad "reference is not Name"
  pure v
private def levelV (vs : Array Value) (j : Json) : Except String Level := do
  let .level v ← val vs j | bad "reference is not Level"
  pure v
private def subV (vs : Array Value) (j : Json) : Except String Substring.Raw := do
  let .substring v ← val vs j | bad "reference is not Substring"
  pure v
private def infoV (vs : Array Value) (j : Json) : Except String SourceInfo := do
  let .info v ← val vs j | bad "reference is not SourceInfo"
  pure v
private def syntaxV (vs : Array Value) (j : Json) : Except String Syntax := do
  let .stx v ← val vs j | bad "reference is not Syntax"
  pure v
private def dataV (vs : Array Value) (j : Json) : Except String DataValue := do
  let .data v ← val vs j | bad "reference is not DataValue"
  pure v
private def metaV (vs : Array Value) (j : Json) : Except String MData := do
  let .metadata v ← val vs j | bad "reference is not MData"
  pure v
def exprV (vs : Array Value) (j : Json) : Except String Expr := do
  let .expr v ← val vs j | bad "reference is not Expr"
  pure v
private def binder (j : Json) : Except String BinderInfo := do
  match ← str j with
  | "default" => pure .default | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit | "instImplicit" => pure .instImplicit
  | _ => bad "unknown BinderInfo"
private def preV (vs : Array Value) (j : Json) : Except String Syntax.Preresolved := do
  match ← arr j with
  | #[.str "namespace",n] => return .namespace (← nameV vs n)
  | #[.str "decl",n,fs] => return .decl (← nameV vs n) (← (← arr fs).toList.mapM (stringV vs))
  | _ => bad "invalid Preresolved tag/arity"
private def decodeNode (vs : Array Value) (j : Json) : Except String Value := do
  match ← arr j with
  | #[.str "string",s] => return .string (← str s)
  | #[.str "name.anonymous"] => pure (.name .anonymous)
  | #[.str "name.str",p,s] => return .name (.str (← nameV vs p) (← stringV vs s))
  | #[.str "name.num",p,n] => return .name (.num (← nameV vs p) (← nat n))
  | #[.str "level.zero"] => pure (.level .zero)
  | #[.str "level.succ",u] => return .level (.succ (← levelV vs u))
  | #[.str "level.max",u,v] => return .level (.max (← levelV vs u) (← levelV vs v))
  | #[.str "level.imax",u,v] => return .level (.imax (← levelV vs u) (← levelV vs v))
  | #[.str "level.param",n] => return .level (.param (← nameV vs n))
  | #[.str "level.mvar",n] => return .level (.mvar ⟨← nameV vs n⟩)
  | #[.str "substring",s,a,b] => return .substring ⟨← stringV vs s,⟨← nat a⟩,⟨← nat b⟩⟩
  | #[.str "source.none"] => pure (.info .none)
  | #[.str "source.synthetic",a,b,c] => return .info (.synthetic ⟨← nat a⟩ ⟨← nat b⟩ (← c.getBool?))
  | #[.str "source.original",l,a,t,b] => return .info (.original (← subV vs l) ⟨← nat a⟩ (← subV vs t) ⟨← nat b⟩)
  | #[.str "syntax.missing"] => pure (.stx .missing)
  | #[.str "syntax.atom",i,s] => return .stx (.atom (← infoV vs i) (← stringV vs s))
  | #[.str "syntax.node",i,k,args] => return .stx (.node (← infoV vs i) (← nameV vs k) (← (← arr args).mapM (syntaxV vs)))
  | #[.str "syntax.ident",i,r,n,pre] => return .stx (.ident (← infoV vs i) (← subV vs r) (← nameV vs n) (← (← arr pre).toList.mapM (preV vs)))
  | #[.str "data.string",s] => return .data (.ofString (← stringV vs s))
  | #[.str "data.bool",b] => return .data (.ofBool (← b.getBool?))
  | #[.str "data.name",n] => return .data (.ofName (← nameV vs n))
  | #[.str "data.nat",n] => return .data (.ofNat (← nat n))
  | #[.str "data.int",n] => return .data (.ofInt (← integer n))
  | #[.str "data.syntax",s] => return .data (.ofSyntax (← syntaxV vs s))
  | #[.str "metadata",es] =>
      let entries ← (← arr es).toList.mapM fun entry => do
        let #[n,v] ← arr entry | bad "metadata entry arity"
        return (← nameV vs n,← dataV vs v)
      return .metadata ⟨entries⟩
  | #[.str "expr.bvar",i] => return .expr (.bvar (← nat i))
  | #[.str "expr.fvar",n] => return .expr (.fvar ⟨← nameV vs n⟩)
  | #[.str "expr.mvar",n] => return .expr (.mvar ⟨← nameV vs n⟩)
  | #[.str "expr.sort",u] => return .expr (.sort (← levelV vs u))
  | #[.str "expr.const",n,ls] => return .expr (.const (← nameV vs n) (← (← arr ls).toList.mapM (levelV vs)))
  | #[.str "expr.app",f,a] => return .expr (.app (← exprV vs f) (← exprV vs a))
  | #[.str "expr.lam",n,t,b,bi] => return .expr (.lam (← nameV vs n) (← exprV vs t) (← exprV vs b) (← binder bi))
  | #[.str "expr.forall",n,t,b,bi] => return .expr (.forallE (← nameV vs n) (← exprV vs t) (← exprV vs b) (← binder bi))
  | #[.str "expr.let",n,t,v,b,nd] => return .expr (.letE (← nameV vs n) (← exprV vs t) (← exprV vs v) (← exprV vs b) (← nd.getBool?))
  | #[.str "expr.nat",n] => return .expr (.lit (.natVal (← nat n)))
  | #[.str "expr.string",s] => return .expr (.lit (.strVal (← stringV vs s)))
  | #[.str "expr.metadata",m,e] => return .expr (.mdata (← metaV vs m) (← exprV vs e))
  | #[.str "expr.proj",n,i,e] => return .expr (.proj (← nameV vs n) (← nat i) (← exprV vs e))
  | _ => bad "unknown node tag or wrong arity"
def decodeTable (wire : Json) : Except String (Array Value × Array Json) := do
  let #[.str "lean4.raw-expr-dag.v1",ns,rs] ← arr wire | bad "unknown wire version/arity"
  let mut values := #[]
  let mut seen : Std.HashSet Json := {}
  for node in ← arr ns do
    if seen.contains node then bad "duplicate canonical node"
    seen := seen.insert node
    values := values.push (← decodeNode values node)
  let roots ← arr rs
  for root in roots do discard <| exprV values root
  pure (values,roots)
def decode (wire : Json) : Except String (Array Expr) := do
  let (values,roots) ← decodeTable wire
  roots.mapM (exprV values)

end WP.CheckpointRecovery.ExpressionCodec
