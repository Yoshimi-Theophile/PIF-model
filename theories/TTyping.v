From Stdlib Require Import Utf8 List.
From Sulfur Require Import All.
Import ListNotations.

(* Target theory *)

Inductive tsort :=
| tType | tSProp.

Fixpoint tmax S i j :=
  match S with
  | tSProp => 0
  | _ => max i j
  end.

#[variable=tvar]
Sulfur Syntax tterm :=
  | tSort : tsort → nat → tterm
  | tPi : tterm → (tterm → tterm) → tterm
  | tLam : tterm → (tterm → tterm) → tterm
  | tApp : tterm → tterm → tterm

  (* TODO : typing rules *)
  | ttype : nat → tterm
  | tTypeVal : tterm → (tterm → tterm → tterm) →
      (tterm → tterm → tterm → tterm) → tterm
  | tTypeForce : tterm → tterm → tterm
  | tTFEq : tterm
  | tEl : tterm → tterm
  | tFc : tterm → tterm → tterm → tterm

  | tSigma : tterm → (tterm → tterm) → tterm
  | tsig : tterm → tterm → tterm
  | tpi1 : tterm → tterm
  | tpi2 : tterm → tterm
                      
  | tunit : tterm
  | ttt : tterm
  | tunit_elim : (tterm → tterm) → tterm → tterm → tterm
    
  | tbot : tterm
  | tbotelim : tterm → tterm
                                           
  | tEq : tterm → tterm → tterm
  | trefl : tterm → tterm
  | ttransport : (tterm → tterm) → tterm → tterm → tterm → tterm → tterm
    (* ttransport P u v e pu *)

  | tAcc : (tterm → tterm → tterm) → tterm → tterm
  | tAcc_intro :
      (tterm → tterm → tterm) → tterm → (tterm → tterm → tterm) → tterm
  | tAcc_rect :
      (tterm → tterm → tterm) → (tterm → tterm) → 
      (tterm → tterm → tterm) → tterm → tterm → tterm
    (* tAcc_rect R P ih x h *)
.

Sulfur Judgment ttyping : tterm → tterm → Prop
  with context Γ of tterm
    with variable(type_tvar) x A => ttyping x A :=

| ttype_T (i : nat) :
    ─────────────────────────────────────
    ttyping (tSort tType i) (tSort tType (S i))

| ttype_S :
    ─────────────────────────────────────
    ttyping (tSort tSProp 0) (tSort tType 0)
  
| ttype_Pi (S S' : tsort) (i j : nat) A (B : tterm → tterm) :
    ttyping A (tSort S i) ;
    x ↦ A ⊢ ttyping (B x) (tSort S' j)
    ─────────────────────────────────────
    ttyping (tPi A B) (tSort S' (tmax S' i j))

| ttype_Lam (S S' : tsort) (i j : nat) A (B t : tterm → tterm) :
    ttyping A (tSort S i) ;
    x ↦ A ⊢ ttyping (B x) (tSort S' j) ;
    x ↦ A ⊢ ttyping (t x) (B x)
    ─────────────────────────────────────
    ttyping (tLam A t) (tPi A B)

| ttype_App A (B : tterm → tterm) u v :
    ttyping u (tPi A B) ;
    ttyping v A
    ─────────────────────────────────────
    ttyping (tApp u v) (B v)

| ttype_type (i : nat) :
    ─────────────────────────────────────
    ttyping (ttype i) (tSort tType (S i))

| ttype_TypeVal (i : nat) A
  (fA : tterm → tterm → tterm)
  (h : tterm → tterm → tterm → tterm) :
    ttyping A (tSort tType i) ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A) ⊢ ttyping (fA P k) A ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A), p ↦ P ⊢
      ttyping (h P k p) (tEq (fA P k) (tApp k p))
    ─────────────────────────────────────
    ttyping (tTypeVal A fA h) (ttype i)

| ttype_TypeForce (i : nat) P k :
    ttyping P (tSort tSProp 0) ;
    ttyping k (tPi P (fun _ => ttype i))
    ─────────────────────────────────────
    ttyping (tTypeForce P k) (ttype i)
  
| ttype_TFeq (i : nat) P k p :
    ttyping P (tSort tSProp 0) ;
    ttyping k (tPi P (fun _ => ttype i)) ;
    ttyping p P
    ─────────────────────────────────────
    ttyping (tTFEq) (tEq (tTypeForce P k) (tApp k p))

| ttype_El (i : nat) A :
    ttyping A (ttype i)
    ─────────────────────────────────────
    ttyping (tEl A) (tSort tType i)

| ttype_Fc (i : nat) A P k :
    ttyping A (ttype i) ;
    ttyping P (tSort tSProp 0) ;
    ttyping k (tPi P (fun _ => tEl A))
    ─────────────────────────────────────
    ttyping (tFc A P k) (tEl A)

| ttype_Sigma (S S' : tsort) (i j : nat) A (B : tterm → tterm) :
    ttyping A (tSort S i) ;
    x ↦ A ⊢ ttyping (B x) (tSort S' j)
    ─────────────────────────────────────
    ttyping (tSigma A B) (tSort tType (max i j))

| ttype_sig (S S' : tsort) (i j : nat) a A b (B : tterm → tterm) :
    ttyping A (tSort S i) ;
    ttyping a A ;
    x ↦ A ⊢ ttyping (B x) (tSort S' j) ;
    ttyping b (B a)
    ─────────────────────────────────────
    ttyping (tsig a b) (tSigma A B)

| ttype_unit :
    ─────────────────────────────────────
    ttyping tunit (tSort tType 0)

| ttype_tt :
    ─────────────────────────────────────
    ttyping ttt tunit

| ttype_unit_elim (S : tsort) (i : nat) (P : tterm → tterm) u h :
    ttyping u tunit ;
    x ↦ tunit ⊢ ttyping (P x) (tSort S i) ;
    ttyping h (P ttt)
    ─────────────────────────────────────
    ttyping (tunit_elim P h u) (P u)

| ttype_pi1 (S S' : tsort) (i j : nat) x A (B : tterm → tterm) :
    ttyping x (tSigma A B)
    ─────────────────────────────────────
    ttyping (tpi1 x) A

| ttype_pi2 (S S' : tsort) (i j : nat) x A (B : tterm → tterm) :
    ttyping x (tSigma A B)
    ─────────────────────────────────────
    ttyping (tpi2 x) (B (tpi1 x))

| ttype_Eq (S S' : tsort) (i : nat) A u v :
    ttyping A (tSort S i) ;
    ttyping u A ;
    ttyping v A
    ─────────────────────────────────────
    ttyping (tEq u v) (tSort tSProp 0)

| ttype_refl (S : tsort) (i : nat) A u :
    ttyping A (tSort S i) ;
    ttyping u A
    ─────────────────────────────────────
    ttyping (trefl u) (tEq u u)

| ttype_transport (S S' : tsort) (i j : nat) A (P : tterm → tterm) u v e pu :
    ttyping A (tSort S i) ;
    x ↦ A ⊢ ttyping (P x) (tSort S' j) ;
    ttyping u A ;
    ttyping v A ;
    ttyping e (tEq u v) ;
    ttyping pu (P u)
    ─────────────────────────────────────
    ttyping (ttransport P u v e pu) (P v)

| ttype_bot :
    ─────────────────────────────────────
    ttyping tbot (tSort tSProp 0)

| stype_botelim (S : tsort) (i : nat) A b :
    ttyping A (tSort S i) ;
    ttyping b tbot
    ─────────────────────────────────────
    ttyping (tbotelim b) A

| ttype_Acc (S S' : tsort) (i j : nat) A (R : tterm → tterm → tterm) x :
    ttyping A (tSort S i) ;
    a ↦ A, b ↦ A ⊢ ttyping (R a b) (tSort S' j) ;
    ttyping x A
    ─────────────────────────────────────
    ttyping (tAcc R x) (tSort tSProp 0)

| ttype_Acc_intro (S S' : tsort) (i j : nat) A
  (R : tterm → tterm → tterm) x (h : tterm → tterm → tterm) :
    ttyping A (tSort S i) ;
    a ↦ A, b ↦ A ⊢ ttyping (R a b) (tSort S' j) ;
    ttyping x A ;
    y ↦ A, hr ↦ R y x ⊢ ttyping (h y hr) (tAcc R y)
    ─────────────────────────────────────
    ttyping (tAcc_intro R x h) (tAcc R x)

| ttype_Acc_rect (S S' S'' : tsort) (i j k : nat) A (R : tterm → tterm → tterm)
  (P : tterm → tterm) x (ih : tterm → tterm → tterm) h :
    ttyping A (tSort S i) ;
    a ↦ A, b ↦ A ⊢ ttyping (R a b) (tSort S' j) ;
    x ↦ A ⊢ ttyping (P x) (tSort S'' j) ;
    ttyping x A ;
    x ↦ A, hp ↦ tPi A (fun y => tPi (R y x) (fun _ => P y)) ⊢
      ttyping (ih x hp) (P x) ;
    ttyping h (tAcc R x)
    ─────────────────────────────────────
    ttyping (tAcc_rect R P ih x h) (tAcc R x)

| ttype_conv (S : tsort) (i : nat) A A' t :
    ttyping t A ;
    tconv A A' (tSort S i)
    ─────────────────────────────────────
    ttyping t A'

| ttype_cumul (i j : nat) A :
    ttyping A (tSort tType i) ;
    {{ i < j }}
    ─────────────────────────────────────
    ttyping A (tSort tType j)

with tconv : tterm → tterm → tterm → Prop
  with context Γ :=
         
| tbeta A (B b : tterm → tterm) u :
    x ↦ A ⊢ ttyping (b x) (B x) ;
    ttyping u A
    ────────────────────────────────────
    tconv (tApp (tLam A b) u) (b u) (B u)

| tcong_Pi (S S' : tsort) (i j : nat) A A' (B B' : tterm → tterm) :
    tconv A A' (tSort S i) ;
    x ↦ A ⊢ tconv (B x) (B' x) (tSort S' j)
    ──────────────────────────────────────────
    tconv (tPi A B) (tPi A' B') (tSort S' (tmax S' i j))

| tcong_lam (S : tsort) (i : nat) A A' (B b b' : tterm → tterm) :
    tconv A A' (tSort S i) ;
    x ↦ A ⊢ tconv (b x) (b' x) (B x)
    ─────────────────────────────────────
    tconv (tLam A b) (tLam A' b') (tPi A B)

| tcong_app A (B : tterm → tterm) u u' v v' :
    tconv u u' (tPi A B) ;
    tconv v v' A
    ─────────────────────────────────────
    tconv (tApp u v) (tApp u' v') (B u)

| tconv_El (i : nat) A
  (fA : tterm → tterm → tterm)
  (h : tterm → tterm → tterm → tterm) :
    ttyping A (tSort tType i) ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A) ⊢ ttyping (fA P k) A ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A), p ↦ P ⊢
      ttyping (h P k p) (tEq (fA P k) (tApp k p))
    ─────────────────────────────────────
    tconv (tEl (tTypeVal A fA h)) A (tSort tType i)

| tconv_Fc (i : nat) A
  (fA : tterm → tterm → tterm)
  (h : tterm → tterm → tterm → tterm) P k :
    ttyping A (tSort tType i) ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A) ⊢ ttyping (fA P k) A ;
    P ↦ tSort tSProp 0 , k ↦ tPi P (fun _ => A), p ↦ P ⊢
      ttyping (h P k p) (tEq (fA P k) (tApp k p))
    ─────────────────────────────────────
    tconv (tFc (tTypeVal A fA h) P k) (fA P k) A
    
| tconv_pi1 (S : tsort) (i : nat) u v A (B : tterm → tterm) :
    ttyping u A ;
    x ↦ A ⊢ ttyping (B x) (tSort S i) ; 
    ttyping v (B u)
    ─────────────────────────────────────
    tconv (tpi1 (tsig u v)) u A

| tconv_pi2 (S : tsort) (i : nat) u v A (B : tterm → tterm) :
    ttyping u A ;
    x ↦ A ⊢ ttyping (B x) (tSort S i) ; 
    ttyping v (B u)
    ─────────────────────────────────────
    tconv (tpi2 (tsig u v)) v (B u)

| tconv_refl u A :
    ttyping u A
    ─────────────────────────────────────
    tconv u u A

| tconv_sym u v A :
    tconv u v A
    ─────────────────────────────────────
    tconv v u A

| tconv_trans u v w A :
    tconv u v A ;
    tconv v w A
    ─────────────────────────────────────
    tconv u w A

| tproof_irr u v A :
    ttyping A (tSort tSProp 0) ;
    ttyping u A ;
    ttyping v A
    ─────────────────────────────────────
    tconv u v A
.

Instance: ttyping_obligations.
Proof. red. auto. Qed.
