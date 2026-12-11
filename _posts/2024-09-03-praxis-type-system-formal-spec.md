---
layout: post
title:  "The Praxis Type System (Formal Specification)"
tags: praxis type-system affine-types linear-types
comments: true
last_modified_at: 2026-12-11
---

*This post formally defines the type system [introduced informally in this post]({% post_url 2024-09-03-praxis-type-system %}).*
$$
\def\ref{\mathcal{\&}}
\def\view{\mathcal{?}}
\def\identity{\mathcal{@}}
\def\value{\mathcal{!}}
\newcommand{\label}[1]{\rm {\small #1}}
\newcommand{\type}[3]{A, #1 \vdash #2 \dashv #3}
$$

---
<br/>

# Type Operators

Type operators are defined as any of the following:
* the identity view $$\identity$$,
* a reference label $$\ref{l}$$,
* a reference variable $$\ref{r}$$,
* a view variable $$\view{v}$$,
* a set of any combination of the above.

The application of a type operator, which I'll denote using $$\star$$, is a construct distinct from (regular) type application.

In addition, the type system supports *value variables*, denoted $$\value{a}$$, which can only unify with types that do not have a top-level type operator application.

# Normalisation

Types are subject to *normalisation*. Let $$A \vdash C$$ mean the type constraint $$C$$ follows from the set of axioms $$A$$. Then normalisation is the reflexive transitive closure of $$\leadsto_A$$ defined below, applied anywhere within a type:

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$(\identity \star \tau) \leadsto_A \tau$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$A \vdash$ Copy $\tau$}
\UnaryInfC{$(\omega \star \tau) \leadsto_A \tau$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$ \omega_1 \star (\omega_2 \star \tau) \leadsto_A \{ \omega_1, \omega_2 \} \star \tau $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$\{ \} \leadsto_A \identity $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$\{ \omega \} \leadsto_A \omega $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$ \identity \in \{ \omega_1, \dots, \omega_n \} $}
\UnaryInfC{$\{ \omega_1, \dots, \omega_n \} \leadsto_A \{ \omega_1, \dots, \omega_n \} \setminus \{ \identity \} $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\omega_i = \{ \psi_1, \dots, \psi_m \} $}
\UnaryInfC{$\{ \omega_1, \dots, \omega_n \} \leadsto_A \{ \omega_1 \dots \omega_{i-1}, \psi_1, \dots, \psi_m, \omega_{i+1}, \dots, \omega_n \} $}
\end{prooftree}
$$

<br/>

From here on, all types are fully normalised.

# Kinds

We can now formally specify the kind judgement $$K \vdash \tau : \kappa$$, where $$K$$ is a kind context, $$\tau$$ is a type, and $$\kappa$$ is a kind.

The kind of a type variable is determined by its flavour: a reference variable $$\ref{r}$$ has kind $$\text{Ref}$$, a view variable $$\view{v}$$ has kind $$\text{View}$$, and any other type variable ($$a$$ or $$\value{a}$$) has a kind which is neither $$\text{Ref}$$ nor $$\text{View}$$.

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$K \vdash \identity :$ View}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$K \vdash \ref{l} :$ Ref}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$K \vdash () :$ Type}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \sigma :$ Type}
\AxiomC{$K \vdash \tau :$ Type}
\BinaryInfC{$K \vdash (\sigma, \tau) :$ Type}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \sigma :$ Type}
\AxiomC{$K \vdash \tau :$ Type}
\BinaryInfC{$K \vdash (\sigma \rightarrow \tau) :$ Type}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\tau : \kappa \in K$}
\UnaryInfC{$K \vdash \tau : \kappa$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \omega_1 : \text{Ref}$}
\noLine
\UnaryInfC{$\rlap{\dots}\phantom{K \vdash \omega_n : \text{Ref}}$}
\noLine
\UnaryInfC{$K \vdash \omega_n : \text{Ref}$}
\AxiomC{$|\{ \omega_1, \dots, \omega_n \}| \geq 2$}
\BinaryInfC{$K \vdash \{ \omega_1, \dots, \omega_n \} : \text{Ref} $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \omega_1 : \kappa_1$}
\noLine
\UnaryInfC{$\rlap{\dots}\phantom{K \vdash \omega_n : \kappa_n}$}
\noLine
\UnaryInfC{$K \vdash \omega_n : \kappa_n$}
\AxiomC{$\{ \kappa_1, \dots, \kappa_n \} \subseteq \{ \text{Ref}, \text{View} \} $}
\AxiomC{$\{ \kappa_1, \dots, \kappa_n \} \neq \{ \text{Ref} \} $}
\AxiomC{$|\{ \omega_1, \dots, \omega_n \}| \geq 2$}
\QuaternaryInfC{$K \vdash \{ \omega_1, \dots, \omega_n \} : \text{View} $}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \sigma : \kappa_1 \rightarrow \kappa_2$}
\AxiomC{$K \vdash \tau : \kappa$}
\AxiomC{$\kappa \leq \kappa_1$}
\TrinaryInfC{$K \vdash (\sigma \: \tau) : \kappa_2$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \sigma : $ Ref}
\AxiomC{$K \vdash \tau :$ Type}
\BinaryInfC{$K \vdash (\sigma \star \tau) : $ Type}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \sigma :$ View}
\AxiomC{$K \vdash \tau :$ Type}
\BinaryInfC{$K \vdash (\sigma \star \tau) : $ Type}
\end{prooftree}
$$

<br/>

The application rule uses *subkinding*, since references have kind $$\text{Ref}$$ but we wish to use them to instantiate both reference variables *and* view variables:

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$\kappa \leq \kappa$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$\text{Ref} \leq \text{View}$}
\end{prooftree}
$$

<br/>

# Subtyping

A reference can be used where a larger set of references is expected. For example, two references with different labels $$\ref{l_1}$$ and $$\ref{l_2}$$ can both be passed for a single view variable, which is then instantiated to $$\{ \ref{l_1}, \ref{l_2} \}$$.

The subtyping judgement $$\sigma \leq \tau$$ is defined below, with $$K$$ the kind context. Treat a type operator that is not a set as the singleton set containing it.

The premise $$K \vdash \omega_1 : \text{Ref}$$ means a value or a view can not be widened: a reference is only ever created by a read.

<br/>

$$
\begin{prooftree}
\AxiomC{}
\UnaryInfC{$\tau \leq \tau$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$K \vdash \omega_1 : \text{Ref}$}
\AxiomC{$\omega_1 \subseteq \omega_2$}
\BinaryInfC{$(\omega_1 \star \tau) \leq (\omega_2 \star \tau)$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\sigma_1 \leq \sigma_2$}
\AxiomC{$\tau_1 \leq \tau_2$}
\BinaryInfC{$(\sigma_1, \tau_1) \leq (\sigma_2, \tau_2)$}
\end{prooftree}
$$

<br/>

# Types

Instead of the usual typing judgement, we will use a judgement of the form:

$$\type{\Gamma}{e : \tau}{\Gamma'}$$

Here $$\Gamma$$ and $$\Gamma'$$ are both type contexts, $$e$$ is an expression and $$\tau$$ is a type. We think of $$\Gamma$$ as the *input* context and $$\Gamma'$$ as the *output* context, with $$\Gamma' \subseteq \Gamma$$. The idea is for the difference $$\Gamma \setminus \Gamma'$$ to be the affine variables that have been used in $$e$$, allowing us to keep track of where they are used to ensure they are not used more than once.

Global (top-level) variables are kept in a separate context $$G$$, which is left implicit in the rules below. Globals are never consumed, and every use of a global is a read with the reference label $$\ref{\text{'static}}$$.

We can now define the core typing rules, simplified to consider only monomorphic types.

<br/>

$$
\begin{prooftree}
\AxiomC{$x : \tau \in \Gamma$}
\AxiomC{$A \nvdash$ Copy $\tau$}
\RightLabel{${\rm {\small VAR(AFFINE)}}$}
\BinaryInfC{$\type{\Gamma}{x : \tau}{\Gamma \setminus \{x\}}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$x : \tau \in \Gamma$}
\AxiomC{$A \vdash$ Copy $\tau$}
\RightLabel{${\rm {\small VAR(COPY)}}$}
\BinaryInfC{$\type{\Gamma}{x : \tau}{\Gamma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$x : \tau \in G$}
\RightLabel{${\rm {\small VAR(GLOBAL)}}$}
\UnaryInfC{$\type{\Gamma}{x : (\ref{\text{'static}} \star \tau)}{\Gamma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{}
\RightLabel{${\rm {\small UNIT}}$}
\UnaryInfC{$\type{\Gamma}{() : ()}{\Gamma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\type{\Gamma_1}{e_1 : \sigma}{\Gamma_2}$}
\AxiomC{$\type{\Gamma_2}{e_2 : \tau}{\Gamma_3}$}
\RightLabel{${\rm {\small PAIR}}$}
\BinaryInfC{$\type{\Gamma_1}{(e_1, e_2) : (\sigma, \tau)}{\Gamma_3}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\mathbf{datatype} \: \tau = C_1 \: \sigma_1 \mid \cdots \mid C_n \: \sigma_n$}
\RightLabel{${\rm {\small CONS}}$}
\UnaryInfC{$\type{\Gamma}{C_i : \sigma_i \rightarrow \tau}{\Gamma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\type{\Gamma_1}{e_1 : \sigma \rightarrow \tau}{\Gamma_2}$}
\AxiomC{$\type{\Gamma_2}{e_2 : \sigma'}{\Gamma_3}$}
\AxiomC{$\sigma' \leq \sigma$}
\RightLabel{${\rm {\small APP}}$}
\TrinaryInfC{$\type{\Gamma_1}{(e_1 \: e_2) : \tau}{\Gamma_3}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\Gamma_{\text{Capture}} = \{ y : \rho \mid \mbox{Capture $\rho$ for $y : \rho \in \Gamma$} \}$}
\AxiomC{$\type{\Gamma_{\text{Capture}}, x : \sigma}{e : \tau}{\Gamma'}$}
\RightLabel{${\rm {\small ABS}}$}
\BinaryInfC{$\type{\Gamma}{(\lambda x : \sigma.\: e) : \sigma \rightarrow \tau}{\Gamma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\type{\Gamma_1}{e_1 : \sigma}{\Gamma_2}$}
\AxiomC{$\type{\Gamma_2, x : \sigma}{e_2 : \tau}{\Gamma_3}$}
\AxiomC{$x \in \Gamma_3 \Rightarrow A \vdash \text{Drop} \: \sigma$}
\RightLabel{${\rm {\small LET}}$}
\TrinaryInfC{$\type{\Gamma_1}{(\mathbf{let} \: x = e_1 \: \mathbf{in} \: e_2) : \tau}{\Gamma_3 \setminus \{x \}}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\type{\Gamma_1, x : (\ref{l} \star \sigma)}{e : \tau}{\Gamma_2, x : (\ref{l} \star \sigma)}$}
\AxiomC{$\ref{l} \notin \tau$}
\RightLabel{${\rm {\small READ}}$}
\BinaryInfC{$\type{\Gamma_1, x : \sigma}{(\mathbf{read} \: x \: \mathbf{in} \: e) : \tau}{\Gamma_2, x : \sigma}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\type{\Gamma_1}{e_1 : (\omega \star (\sigma_1, \sigma_2)) }{\Gamma_2}$}
\AxiomC{$\type{\Gamma_2, x : (\omega \star \sigma_1), y : (\omega \star \sigma_2) }{e_2 : \tau}{\Gamma_3}$}
\AxiomC{$z : \rho \in \Gamma_3, z \in \{x, y\} \Rightarrow A \vdash \text{Drop} \: \rho$}
\RightLabel{${\rm {\small UNPAIR}}$}
\TrinaryInfC{$\type{\Gamma_1}{(\mathbf{let} \: (x, y) = e_1 \: \mathbf{in} \: e_2) : \tau}{\Gamma_3 \setminus \{x, y \}}$}
\end{prooftree}
$$

<br/>

$$
\begin{prooftree}
\AxiomC{$\mathbf{datatype} \: \tau = C_1 \: \sigma_1 \mid \cdots \mid C_n \: \sigma_n$}
\AxiomC{$\type{\Gamma}{e : (\omega \star \tau)}{\Gamma'}$}
\AxiomC{$\type{\Gamma', x_1 : (\omega \star \sigma_1)}{e_1 : \rho}{\Gamma_1}$}
\noLine
\UnaryInfC{$\rlap{\dots}\phantom{\type{\Gamma', x_1 : (\omega \star \sigma_1)}{e_1 : \rho}{\Gamma_1}}$}
\noLine
\UnaryInfC{$\type{\Gamma', x_n : (\omega \star \sigma_n)}{e_n : \rho}{\Gamma_n}$}
\AxiomC{$y : \pi \in \Gamma_i \setminus \textstyle\bigcap_j \Gamma_j \Rightarrow A \vdash \text{Drop} \: \pi$}
\RightLabel{${\rm {\small CASE}}$}
\QuaternaryInfC{$\type{\Gamma}{(\mathbf{case} \: e \: \mathbf{of} \: C_1 \: x_1 \rightarrow e_1 \mid \cdots \mid C_n \: x_n \rightarrow e_n) : \rho}{\textstyle\bigcap_i \Gamma_i}$}
\end{prooftree}
$$

<br/>

