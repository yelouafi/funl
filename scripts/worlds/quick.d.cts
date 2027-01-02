/** The same checker with machine integers, for searching; see build.sh. */
declare function load(programsHaveLetters: boolean): {
  answer(request: string): string;
  /** Asked often while it answers: whether to stop, and say that time is over. */
  stopWhen(isOver: () => boolean): void;
};
export = load;
